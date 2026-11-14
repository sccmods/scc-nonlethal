// ConvictionNonLethal - Ultimate ASI Loader plugin for Splinter Cell: Conviction (PC, Conviction_game.exe 1.04).
//
// A knockout key: press it next to a guard and Sam does the game's own non-lethal takedown (the
// Sam_H2H_PreGrabStnd*_NonLethalKill1 animations) and the guard ends up unconscious, not dead. The normal
// melee key still kills. The game already has all of this for Police-class NPCs (the Russian SWAT in the
// Deniable Ops Banya police raid); the mod switches it on for the guard you choose.
//
// How the game does it (see notes\non-lethal.md):
//   * Pawn vfunc +0x730 "IsNonLethalTarget" (AEAIPawn 0x4B4A46: m_iNPCClass == Police, or +0xA64 == 1, or
//     m_bForcedFriendly) is asked by the takedown code:
//       - PrepareAttackState prompt 0x755A8F, death-from-above prompt 0x704564, ledge prompt 0x73F2DD:
//         true -> the button tip is "Knockout" (action prompt 0x84) instead of the kill prompt
//       - PrepareAttackState begin (call at 0x7566E1): true -> state flag +0x1C4 |= 0x100
//       - StealthKillState anim setup 0x75BB08: anim variable 0x57 (type HitType: Normal/Spin/NonLethal)
//         = 2 when true. In MoveMgrNamed.bin the "NonLethal" group (HitType == NonLethal) holds the
//         nonlethalkill1 / nonlethalkilled anims, the "Lethal" group the normal kills
//       - death-from-above setup 0x703E47: true -> anim variable 0x1F = 1
//     It is also asked by the mark manager (0x777252, "NonLethal" marker = cannot execute) and by the
//     execute checks 0x4BF4E9 / 0x4BF547. The mod answers true only to the takedown call sites, matched
//     by return address, so marking and executions are unchanged.
//   * The takedown kill is Kill(player, damage class 2) at anim event 7 (0x75B706). When the pawn dies,
//     OnKilled (+0x624, AEAIPawn 0x4C217D) -> Died 0x55B6C8 send PAWN_UNCONSCIOUS instead of PAWN_DEAD
//     when EPawn.bDieUnconscious (pawn+0x6A0 bit 0x4) is set; the AI then treats the body as unconscious.
//     The mod sets that bit for the knocked-out guard just before OnKilled runs.
//   * The melee button is eActionType_PressB (7) / ReleaseB (0x1F), sent to the player's
//     UPlayerActionSelector (vtable 0x10A90D4) through vfunc +0x84 (0x765FEC). The selector's per-frame
//     vfunc +0x60 (0x765EF0) runs on the game thread; the mod sends the press from there.
//   * Knockout noise (KnockoutNoise %): takedown sounds are AI events broadcast by 0x586161 (cdecl: event*,
//     int, int, int). Each guard hears one when it is within the event's diversion-table range (row +0xC,
//     AIManager +0x5AC, index class*256 + event; CanPerceive 0x6B7974). The mod redirects the 7 takedown
//     senders (grab 0xDF, H2H death 0x82, human-shield death 0x51, struggling 0x2A, body fall 0xE4) and, when
//     the victim (event +0x14) is being knocked out, scales that range for the duration of the broadcast.
//   * SegregateAnimations: the move graph Animations\MoveMgr.bin (Conviction.umd) picks the takedown clip by
//     anim variable 0x0E RandomPercentage (McIF range conditions). The game's NonLethal group also holds a
//     few kill clips; the mod rewrites 16 of those ranges while the graph is read (CreateFileReader call at
//     0x7C722F) so knockouts only use knockout clips. The Lethal group holds kill clips only.
//   * NoDeathRattle: the dying voice line is a bark (ONO_DIE / ONO_DIE_ST) requested through bark manager
//     +0x5C when the dying behavior starts. The mod refuses it (like the game's own refusal) for pawns that
//     went down unconscious, chaining whatever the slot holds.
//
// Co-op: both PCs run the whole simulation (lockstep), so every knockout decision must come out the same
// on both. The knockout key and the Toggle state exist on one PC only, so in a networked session
// ([0x142DFC4] != 0) Key and Toggle modes do nothing (takedowns kill as usual) and the key's melee press is
// never sent. Mode=Always works there: it depends on the INI only (Conviction.Sync gives the guest the
// host's). The knockout lists age by the level's TimeSeconds, which both PCs share, not by the PC clock.
// Split screen (offline): Key and Toggle are player 1's. A takedown counts when player 1 is the attacker
// (the killer at death; for the takedown code's own calls, the player nearer the victim).
//
// Every address is checked against its expected bytes first; on any mismatch nothing is patched.

#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <intrin.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <share.h>
#include <initializer_list>
#define SCC_LOG_LOCK  // Log() serialises on g_logLock
#include "scc.h"

using scc::g_log;
using scc::g_logLock;
using scc::g_pid;
using scc::IsGameProcess;
using scc::OpenLog;
using scc::Log;
using scc::ParseKey;
using scc::GameIsForeground;
using scc::CheckBytes;

#pragma intrinsic(_ReturnAddress)

namespace {

// ---------------------------------------------------------------------------------------------
// Game addresses (Conviction_game.exe, image base 0x400000, no ASLR)
// ---------------------------------------------------------------------------------------------
constexpr DWORD VT_AIPawn = 0x00FFDB2C;       // AEAIPawn
constexpr DWORD VT_CitizenPawn = 0x00FFE284;  // AEAICitizenPawn
constexpr DWORD VT_Selector = 0x010A90D4;     // UPlayerActionSelector

constexpr DWORD SLOT_OnKilled = 0x624;
constexpr DWORD FN_AIOnKilled = 0x004C217D;   // void __thiscall(pawn, killer, int damageType, char, int), ret 0x10
constexpr DWORD SLOT_IsNonLethal = 0x730;
constexpr DWORD FN_IsNonLethal = 0x004B4A46;  // int __thiscall(pawn), ret
constexpr DWORD SLOT_SelTick = 0x60;
constexpr DWORD FN_SelTick = 0x00765EF0;      // int __thiscall(selector, int), ret 4
constexpr DWORD SLOT_SelAction = 0x84;
constexpr DWORD FN_SelAction = 0x00765FEC;    // void __thiscall(selector, int eActionType), ret 4
constexpr DWORD SEL_Controller = 0x44;         // set by selector init (vfunc +0x5C)
constexpr DWORD FN_GetEngine = 0x00792C63;     // UGameEngine* __cdecl()
constexpr DWORD FN_LocalController = 0x00796F8A;  // APlayerController* __thiscall(engine)
constexpr DWORD ENG_Flags = 0x1FC;             // bit 0x100: split screen
constexpr DWORD ENG_Viewport2 = 0x210;         // split screen: player 2's viewport (+0x30 its controller)
constexpr DWORD VP_Controller = 0x30;
constexpr DWORD PC_Pawn = 0x388;
constexpr DWORD ACTOR_Location = 0x94;

constexpr int ACT_PressB = 7;
constexpr int ACT_HoldB = 8;
constexpr int ACT_ReleaseB = 0x1F;

constexpr DWORD G_NetSession = 0x0142DFC4;     // != 0: networked lockstep session
constexpr DWORD AIM_LevelInfo = 0x130;         // AIManager (0x5817C7) -> LevelInfo
constexpr DWORD LI_TimeSeconds = 0x688;        // float, the level's game time

constexpr DWORD ACTOR_Flags64 = 0x64;          // bit 0x100000: player pawn
constexpr DWORD ACTOR_PlayerBit = 0x100000;
constexpr DWORD PAWN_Bools6A0 = 0x6A0;         // EPawn bool dword: bit 0x4 bDieUnconscious
constexpr DWORD BIT_DieUnconscious = 0x4;
constexpr DWORD PAWN_Bools680 = 0x680;         // EPawn bool dword: bit 0x20000 bIsFriendly
constexpr DWORD BIT_IsFriendly = 0x20000;

// Noise
constexpr DWORD FN_Broadcast = 0x00586161;     // void __cdecl(event*, int, int, int): send an AI event to every guard
constexpr DWORD FN_GetAIManager = 0x005817C7;  // AEAIManager* __cdecl()
constexpr DWORD AIM_Diversions = 0x5AC;        // row array (0x38 bytes per row, index class*256 + event)
constexpr DWORD AIM_DiversionCount = 0x5B0;
constexpr DWORD ROW_Size = 0x38;
constexpr DWORD ROW_Range = 0x0C;              // fRange (what CanPerceive compares against)
constexpr int kSoldierClasses = 5;
struct NoiseSite {
    DWORD call;  // E8 rel32 -> FN_Broadcast
    const char* what;
};
const NoiseSite kNoiseSites[] = {
    {0x00755A50, "grab (HEAR_STEALTH_GRAB)"},
    {0x0075C092, "takedown (HEAR_H2H_DEATH / HUMAN_SHIELD_DEATH)"},
    {0x007595B5, "melee kill (HEAR_H2H_DEATH)"},
    {0x007537EB, "takedown (HEAR_H2H_DEATH)"},
    {0x00705119, "death from above (HEAR_H2H_DEATH)"},
    {0x00702446, "struggle (HEAR_NPC_STRUGGLING)"},
    {0x004C09E3, "body fall (HEAR_BODY_FALL)"},
};
constexpr int EV_H2HDeath = 0x82, EV_ShieldDeath = 0x51, EV_Grab = 0xDF, EV_Struggling = 0x2A, EV_BodyFall = 0xE4;

// Death rattle (NoDeathRattle): bark manager Request, int __thiscall(mgr, pawn, FString key by value,
// int x5), ret 0x24; the callee frees the key. A dead pawn may only say ONO_DIE / ONO_DIE_ST (0x6C204F).
constexpr DWORD VT_BarkManager = 0x01063F54;   // UEAIBarkManager
constexpr DWORD SLOT_BarkRequest = 0x5C;
constexpr DWORD FN_BarkRequest = 0x006C1D67;
constexpr DWORD FN_FStringFree = 0x0040C431;   // void __thiscall(FString*)
constexpr DWORD PAWN_VSLOT_BarkFailed = 0x650; // void __thiscall(pawn, FString*, int, int, int)

// Move graph (SegregateAnimations)
constexpr DWORD SITE_MoveMgrOpen = 0x007C722F;  // mov ecx,[GFileManager]; push eax; call [esi+10h]
constexpr DWORD G_FileManager = 0x01265EE4;
constexpr DWORD MOVEMGR_Size = 4977011;         // animations/movemgr.bin in Conviction.umd
constexpr DWORD AR_Serialize = 0x08;            // FArchive vtable: Serialize(void*, int)
constexpr DWORD AR_Tell = 0x34;
constexpr DWORD AR_TotalSize = 0x38;
struct RangePatch {
    DWORD off;  // McIF block +12: two big-endian floats (min, max)
    float omin, omax, nmin, nmax;
    const char* clip;
};
#include "segregate_table.h"

// Callers of +0x730 that belong to the takedown code (return addresses = call + 6).
enum class Site { None, Prompt, Commit };
struct CallSite {
    DWORD ret;
    Site kind;
    const char* what;
};
const CallSite kSites[] = {
    {0x00755AD7, Site::Prompt, "takedown prompt"},
    {0x0070458D, Site::Prompt, "death-from-above prompt"},
    {0x0073F2F7, Site::Prompt, "ledge prompt"},
    {0x007566E7, Site::Commit, "takedown start"},
    {0x0075BC0F, Site::Commit, "standing takedown animation"},
    {0x00703F42, Site::Commit, "death-from-above animation"},
};

struct Sig {
    DWORD va;
    const char* hex;
    const char* what;
};

const Sig kSigs[] = {
    {FN_AIOnKilled, "55 8B EC 53 8B D9 8D 83 24 0C 00 00 83 38 00 56", "AEAIPawn::OnKilled"},
    {0x0055B6C8, "55 8B EC 83 EC 24 53 56 57 8B F1 8B 86 30 01 00", "AEPawn::Died"},
    {0x0055B7D3, "F6 86 A0 06 00 00 04 0F 85 9D 00 00 00 F7 86 80 06 00 00 00 00 02 00", "Died: bDieUnconscious test"},
    {0x004C2267, "F6 83 A0 06 00 00 04 75 12 F7 83 80 06 00 00 00 00 02 00 74 0D 83 7D 0C 02", "OnKilled: co-op spawner event test"},
    {0x0055B52E, "FF 92 24 06 00 00", "TakeDamage -> OnKilled"},
    {FN_IsNonLethal, "33 C0 40 39 81 50 0A 00 00 74 16 39 81 64 0A 00 00 74 0E F7 81 58 0A 00 00 00 00 00 40 75 02 33 C0 C3",
     "AEAIPawn::IsNonLethalTarget"},
    {FN_SelTick, "53 33 DB 43 84 1D A0 8C 42 01 56 8B F1 75 17", "UPlayerActionSelector tick"},
    {FN_SelAction, "56 57 8B 7C 24 0C 57 8B F1 E8 49 FB FF FF 8B CE", "UPlayerActionSelector::OnAction"},
    {0x00765143, "56 57 8B 7C 24 0C 8B F1 8B CF 89 7E 44", "UPlayerActionSelector init"},
    {FN_GetEngine, "83 3D 78 21 3A 01 00 75 09 A1 70 23 3A 01", "GetEngine"},
    {FN_LocalController, "8B 81 9C 01 00 00 56 33 F6 3B C6 75", "GetLocalController"},
    {0x0075BC09, "FF 90 30 07 00 00 85 C0 74 04 6A 02 EB 01 55 6A 57", "StealthKill: HitType = NonLethal"},
    {0x00703F3C, "FF 90 30 07 00 00 85 C0", "DFA: non-lethal test"},
    {0x007566E1, "FF 90 30 07 00 00 85 C0", "PrepareAttack: non-lethal test"},
    {0x00755AD1, "FF 90 30 07 00 00 85 C0", "PrepareAttack prompt"},
    {0x00704587, "FF 90 30 07 00 00", "DFA prompt"},
    {0x0073F2F1, "FF 90 30 07 00 00", "ledge prompt"},
};

const Sig kNoiseSigs[] = {
    {FN_Broadcast, "55 8B EC 83 EC 58 53 57 E8 59 B6 FF FF 8B D8 33", "AI event broadcast"},
    {FN_GetAIManager, "E8 69 0F 01 00 85 C0 74 07 8B 80 B8 11 00 00 C3", "AIManager accessor"},
};

const Sig kGraphSig = {SITE_MoveMgrOpen, "8B 0D E4 5E 26 01 50 FF 56 10", "MoveMgr.bin CreateFileReader call"};

const Sig kRattleSigs[] = {
    {FN_BarkRequest, "55 8B EC 83 EC 54 53 56 8B 75 08 85 F6 57 8B F9 0F 84 10 01 00 00", "BarkManager::Request"},
    {FN_FStringFree, "56 8B F1 33 C0 39 46 08 89 46 04", "FString free"},
    // Request: a dead pawn's key must be ONO_DIE (0x1001DB8) or ONO_DIE_ST (0x1001DAC)
    {0x006C2061, "68 B8 1D 00 01 8D 4D 0C E8 9D B5 D4 FF 85 C0 0F 85 5D 01 00 00 68 AC 1D 00 01", "Request: dead pawn keys"},
    {0x004C2717, "53 56 57 8B F9 8B 8F 08 0C 00 00 85 C9", "death bark"},
};

// ---------------------------------------------------------------------------------------------
// Config / log
// ---------------------------------------------------------------------------------------------
enum class Mode { Key, Toggle, Always };

struct Config {
    Mode mode = Mode::Key;
    int key = 'V';
    int padButton = 0;           // XINPUT_GAMEPAD_* mask, 0 = none
    DWORD armMs = 1500;          // Key mode: how long after the press the takedown counts as a knockout
    bool otherTakedowns = true;  // knock out on takedowns without a knockout animation (ledge, human shield...)
    bool civilians = true;
    int knockoutNoise = 50;      // % of the normal AI hearing range for knockout takedown sounds (100 = vanilla)
    bool segregate = true;       // SegregateAnimations: knockouts use knockout clips only
    bool noDeathRattle = true;   // NoDeathRattle: knocked-out guards don't play the dying voice line
    bool toggleBeep = true;
    bool log = true;
    bool logDeaths = true;
    bool logActions = true;
};
Config g_cfg;
char g_dir[MAX_PATH];

int ParsePad(const char* s) {
    while (*s == ' ' || *s == '\t') ++s;
    struct Named { const char* name; int mask; };
    static const Named kNames[] = {
        {"NONE", 0},       {"DPADUP", 0x0001}, {"DPADDOWN", 0x0002}, {"DPADLEFT", 0x0004},
        {"DPADRIGHT", 0x0008}, {"START", 0x0010}, {"BACK", 0x0020}, {"LS", 0x0040}, {"RS", 0x0080},
        {"LB", 0x0100},    {"RB", 0x0200},     {"A", 0x1000},        {"B", 0x2000},
        {"X", 0x4000},     {"Y", 0x8000},
    };
    for (const Named& n : kNames) {
        size_t len = strlen(n.name);
        if (_strnicmp(s, n.name, len) == 0 && !isalnum((unsigned char)s[len])) return n.mask;
    }
    return (int)strtoul(s, nullptr, 0);
}

void LoadConfig() {
    char ini[MAX_PATH], buf[128];
    snprintf(ini, sizeof(ini), "%s\\ConvictionNonLethal.ini", g_dir);
    GetPrivateProfileStringA("MAIN", "Mode", "Key", buf, sizeof(buf), ini);
    if (_strnicmp(buf, "Toggle", 6) == 0) g_cfg.mode = Mode::Toggle;
    else if (_strnicmp(buf, "Always", 6) == 0) g_cfg.mode = Mode::Always;
    else g_cfg.mode = Mode::Key;
    GetPrivateProfileStringA("MAIN", "Key", "V", buf, sizeof(buf), ini);
    // Older versions documented "0 = no key"; keep that meaning instead of the digit key 0.
    g_cfg.key = (strcmp(buf, "0") == 0) ? 0 : ParseKey(buf);
    GetPrivateProfileStringA("MAIN", "PadButton", "None", buf, sizeof(buf), ini);
    g_cfg.padButton = ParsePad(buf);
    int armMs = GetPrivateProfileIntA("MAIN", "ArmMs", 1500, ini);
    g_cfg.armMs = armMs < 0 ? 0 : armMs > 10000 ? 10000 : (DWORD)armMs;
    g_cfg.otherTakedowns = GetPrivateProfileIntA("MAIN", "OtherTakedowns", 1, ini) != 0;
    g_cfg.civilians = GetPrivateProfileIntA("MAIN", "Civilians", 1, ini) != 0;
    g_cfg.knockoutNoise = GetPrivateProfileIntA("MAIN", "KnockoutNoise", 50, ini);
    if (g_cfg.knockoutNoise < 0) g_cfg.knockoutNoise = 0;
    if (g_cfg.knockoutNoise > 1000) g_cfg.knockoutNoise = 1000;
    g_cfg.segregate = GetPrivateProfileIntA("MAIN", "SegregateAnimations", 1, ini) != 0;
    g_cfg.noDeathRattle = GetPrivateProfileIntA("MAIN", "NoDeathRattle", 1, ini) != 0;
    g_cfg.toggleBeep = GetPrivateProfileIntA("MAIN", "ToggleBeep", 1, ini) != 0;
    g_cfg.log = GetPrivateProfileIntA("MAIN", "Log", 1, ini) != 0;
    g_cfg.logDeaths = GetPrivateProfileIntA("MAIN", "LogDeaths", 1, ini) != 0;
    g_cfg.logActions = GetPrivateProfileIntA("MAIN", "LogActions", 1, ini) != 0;
}

// True in a networked co-op session. Unreadable counts as networked (the safe side).
bool Networked() {
    __try {
        return *reinterpret_cast<volatile DWORD*>(G_NetSession) != 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return true;
    }
}

// ---------------------------------------------------------------------------------------------
// Input (polled on a small thread; the game-thread hooks only read the result)
// ---------------------------------------------------------------------------------------------
struct XState {
    DWORD packet;
    WORD buttons;
    BYTE lt, rt;
    SHORT lx, ly, rx, ry;
};
using XInputGetStateFn = DWORD(WINAPI*)(DWORD, XState*);
XInputGetStateFn g_xinput = nullptr;
bool g_xinputTried = false;  // input thread only

// Loads XInput the first time PadButton is set (at start-up or after a ConvictionReload). Runs on the
// input thread: LoadLibrary under the loader lock (DllMain) is not allowed.
void LoadXInput() {
    if (g_xinputTried || !g_cfg.padButton) return;
    g_xinputTried = true;
    for (const char* dll : {"xinput1_4.dll", "xinput1_3.dll", "xinput9_1_0.dll"}) {
        if (HMODULE h = LoadLibraryA(dll)) {
            g_xinput = reinterpret_cast<XInputGetStateFn>(GetProcAddress(h, "XInputGetState"));
            if (g_xinput) {
                Log("Gamepad button read through %s", dll);
                return;
            }
        }
    }
    Log("No XInput DLL found; PadButton ignored");
}

volatile LONG g_toggled = 0;         // Toggle mode state
volatile LONG g_held = 0;            // Key mode: input down right now
volatile LONG g_pressPending = 0;    // Key mode: a press waiting to be sent to the game
volatile LONG g_lastPress = 0;       // Key mode: GetTickCount of the last knockout-key press
volatile LONG g_pressSeq = 0;        // Key mode: knockout-key presses so far
volatile LONG g_cancelSeq = 0;       // g_pressSeq when the normal melee button was last pressed

bool InputDown() {
    if (!GameIsForeground()) return false;
    if (g_cfg.key && (GetAsyncKeyState(g_cfg.key) & 0x8000)) return true;
    if (g_cfg.padButton && g_xinput) {
        for (DWORD i = 0; i < 4; ++i) {
            XState st{};
            if (g_xinput(i, &st) == ERROR_SUCCESS && (st.buttons & g_cfg.padButton) == g_cfg.padButton) return true;
        }
    }
    return false;
}

DWORD WINAPI InputThread(LPVOID) {
    bool prev = false;
    for (;;) {
        LoadXInput();
        bool down = InputDown();
        InterlockedExchange(&g_held, down ? 1 : 0);
        if (down && !prev && g_cfg.mode != Mode::Always && Networked()) {
            Log("Knockout key ignored: networked co-op session (only Mode=Always works there)");
        } else if (down && !prev) {
            if (g_cfg.mode == Mode::Toggle) {
                LONG now = InterlockedXor(&g_toggled, 1) ^ 1;
                Log("Knockout takedowns %s", now ? "ON" : "OFF");
                if (g_cfg.toggleBeep) MessageBeep(now ? MB_ICONASTERISK : MB_OK);
            } else if (g_cfg.mode == Mode::Key) {
                InterlockedExchange(&g_lastPress, (LONG)GetTickCount());
                InterlockedIncrement(&g_pressSeq);
                InterlockedExchange(&g_pressPending, 1);
            }
        }
        prev = down;
        Sleep(5);
    }
}

// Takedowns started now count as knockouts. In Key mode a press of the normal melee button (seen by the
// selector hook; the knockout key's own press is sent past it) cancels the knockout until the next
// knockout-key press, so the kill button always kills and uses the lethal clips.
// In a networked session only Always counts: the key and the toggle exist on this PC only, and the other
// PC must decide every takedown the same way. In split screen Key and Toggle are player 1's only
// (ArmedBy / ArmedNear).
bool Armed() {
    if (g_cfg.mode == Mode::Always) return true;
    if (Networked()) return false;
    switch (g_cfg.mode) {
    case Mode::Toggle: return g_toggled != 0;
    default:
        if (g_pressSeq == 0 || g_cancelSeq == g_pressSeq) return false;
        if (g_held) return true;
        return GetTickCount() - (DWORD)g_lastPress <= g_cfg.armMs;
    }
}

inline DWORD& U32(BYTE* p, DWORD off) { return *reinterpret_cast<DWORD*>(p + off); }
inline BYTE* PTR(BYTE* p, DWORD off) { return reinterpret_cast<BYTE*>(U32(p, off)); }

// Split screen (offline, two players): player 1's and player 2's pawns. False when not split.
bool SplitPawns(BYTE** p1, BYTE** p2) {
    *p1 = *p2 = nullptr;
    BYTE* eng = reinterpret_cast<BYTE* (__cdecl*)()>(FN_GetEngine)();
    if (!eng || !(U32(eng, ENG_Flags) & 0x100)) return false;
    BYTE* pc1 = reinterpret_cast<BYTE*(__fastcall*)(BYTE*, void*)>(FN_LocalController)(eng, nullptr);
    BYTE* vp2 = PTR(eng, ENG_Viewport2);
    BYTE* pc2 = vp2 ? PTR(vp2, VP_Controller) : nullptr;
    if (pc1) *p1 = PTR(pc1, PC_Pawn);
    if (pc2 && pc2 != pc1) *p2 = PTR(pc2, PC_Pawn);
    return true;
}

float Dist2(BYTE* a, BYTE* b) {
    const float* p = reinterpret_cast<const float*>(a + ACTOR_Location);
    const float* q = reinterpret_cast<const float*>(b + ACTOR_Location);
    float dx = p[0] - q[0], dy = p[1] - q[1], dz = p[2] - q[2];
    return dx * dx + dy * dy + dz * dz;
}

// Armed for a takedown by this player pawn: in split screen Key / Toggle count for player 1 only.
bool ArmedBy(BYTE* attacker) {
    if (!Armed()) return false;
    if (g_cfg.mode == Mode::Always) return true;
    __try {
        BYTE *p1, *p2;
        if (!SplitPawns(&p1, &p2) || !p2) return true;
        return attacker && attacker == p1;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return true;
    }
}

// The takedown code's call doesn't name the attacker: in split screen it is the player nearer the victim.
bool ArmedNear(BYTE* victim) {
    if (!Armed()) return false;
    if (g_cfg.mode == Mode::Always) return true;
    __try {
        BYTE *p1, *p2;
        if (!SplitPawns(&p1, &p2) || !p2) return true;
        return p1 && victim && Dist2(p1, victim) <= Dist2(p2, victim);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return true;
    }
}

// ---------------------------------------------------------------------------------------------
// Knockout targets: pawns the takedown code committed to with the knockout flag on.
// Only touched from the game thread.
// ---------------------------------------------------------------------------------------------
// Ages are in level seconds (LevelInfo TimeSeconds: the same on both co-op PCs, restarts with each map).
// The lists are keyed by pawn pointer, so they are emptied on a map load or when the level time goes back.
using GetAIManagerFn = BYTE*(__cdecl*)();
bool g_levelTimeOk = false;

struct KoEntry {
    BYTE* pawn;
    float time;
};
KoEntry g_ko[16];
KoEntry g_silent[32];  // pawns that went down unconscious (NoDeathRattle)
constexpr float KO_TTL = 15.0f;
scc::LevelWatch g_koWatch;

float Now() {
    if (g_levelTimeOk) {
        __try {
            BYTE* aim = reinterpret_cast<GetAIManagerFn>(FN_GetAIManager)();
            BYTE* li = aim ? *reinterpret_cast<BYTE**>(aim + AIM_LevelInfo) : nullptr;
            if (li) {
                float t = *reinterpret_cast<float*>(li + LI_TimeSeconds);
                if (g_koWatch.Changed(li, t)) {
                    memset(g_ko, 0, sizeof(g_ko));
                    memset(g_silent, 0, sizeof(g_silent));
                }
                return t;
            }
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
    }
    return (float)(GetTickCount64() / 1000ull % 1000000ull);  // no level, or the accessor didn't check out
}

// An entry with a later time than now (from an earlier map) is stale too.
bool Live(const KoEntry& e, float now, float ttl) {
    float age = now - e.time;
    return e.pawn && age >= 0.0f && age <= ttl;
}

void RememberKo(BYTE* pawn) {
    float now = Now();
    KoEntry* slot = nullptr;
    for (KoEntry& e : g_ko) {
        if (e.pawn == pawn) {
            e.time = now;
            return;
        }
        if (!slot && !Live(e, now, KO_TTL)) slot = &e;
    }
    if (!slot) {
        slot = &g_ko[0];
        for (KoEntry& e : g_ko)
            if (e.time < slot->time) slot = &e;
    }
    slot->pawn = pawn;
    slot->time = now;
}

bool IsKoListed(BYTE* pawn) {
    float now = Now();
    for (const KoEntry& e : g_ko)
        if (e.pawn == pawn && Live(e, now, KO_TTL)) return true;
    return false;
}

bool TakeKo(BYTE* pawn) {
    float now = Now();
    for (KoEntry& e : g_ko) {
        if (e.pawn == pawn) {
            bool live = Live(e, now, KO_TTL);
            e.pawn = nullptr;
            return live;
        }
    }
    return false;
}

constexpr float SILENT_TTL = 20.0f;

void RememberSilent(BYTE* pawn) {
    float now = Now();
    KoEntry* slot = nullptr;
    for (KoEntry& e : g_silent) {
        if (e.pawn == pawn) {
            slot = &e;
            break;
        }
        if (!slot && !Live(e, now, SILENT_TTL)) slot = &e;
    }
    if (!slot) {
        slot = &g_silent[0];
        for (KoEntry& e : g_silent)
            if (e.time < slot->time) slot = &e;
    }
    slot->pawn = pawn;
    slot->time = now;
}

bool IsSilent(BYTE* pawn) {
    float now = Now();
    for (const KoEntry& e : g_silent)
        if (e.pawn == pawn && Live(e, now, SILENT_TTL)) return true;
    return false;
}

// ---------------------------------------------------------------------------------------------
// Hooks
// ---------------------------------------------------------------------------------------------
using OnKilledFn = void(__fastcall*)(BYTE* pawn, void*, BYTE* killer, int damageType, int b, int x);
using IsNonLethalFn = int(__fastcall*)(BYTE* pawn, void*);
using SelTickFn = int(__fastcall*)(BYTE* sel, void*, int arg);
using SelActionFn = void(__fastcall*)(BYTE* sel, void*, int action);

bool IsPlayerPawn(BYTE* a) {
    __try {
        return a && (U32(a, ACTOR_Flags64) & ACTOR_PlayerBit) != 0;
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        return false;
    }
}

// +0x730: answer "non-lethal target" to the takedown code while the knockout is armed.
const CallSite* FindSite(DWORD ret) {
    for (const CallSite& s : kSites)
        if (s.ret == ret) return &s;
    return nullptr;
}

int IsNonLethal(BYTE* pawn, void* edx, DWORD ret, bool citizen) {
    int r = reinterpret_cast<IsNonLethalFn>(FN_IsNonLethal)(pawn, edx);
    if (r) return r;  // the game's own knockout targets (Police class, forced friendly)
    const CallSite* site = FindSite(ret);
    if (!site) return 0;
    if ((citizen && !g_cfg.civilians) || !ArmedNear(pawn)) {
        // A lethal takedown: forget an earlier, unfinished knockout of the same guard.
        if (site->kind == Site::Commit && TakeKo(pawn) && g_cfg.logActions)
            Log("%s on %p: lethal (earlier knockout cancelled)", site->what, pawn);
        return 0;
    }
    if (site->kind == Site::Commit) {
        RememberKo(pawn);
        if (g_cfg.logActions) Log("%s on %p: knockout", site->what, pawn);
    }
    return 1;
}

int __fastcall Hook_AIIsNonLethal(BYTE* pawn, void* edx) {
    return IsNonLethal(pawn, edx, reinterpret_cast<DWORD>(_ReturnAddress()), false);
}

int __fastcall Hook_CitizenIsNonLethal(BYTE* pawn, void* edx) {
    return IsNonLethal(pawn, edx, reinterpret_cast<DWORD>(_ReturnAddress()), true);
}

// +0x624: the guard's death. Knocked-out guards die "unconscious".
void Decide(BYTE* pawn, BYTE* killer, int damageType, bool citizen) {
    bool byPlayer = IsPlayerPawn(killer);
    int type = damageType & 0xFF;
    bool melee = type == 2;
    bool listed = TakeKo(pawn);
    bool already = (U32(pawn, PAWN_Bools6A0) & BIT_DieUnconscious) != 0;
    bool friendly = (U32(pawn, PAWN_Bools680) & BIT_IsFriendly) != 0;
    const char* why = nullptr;
    if (byPlayer && melee && (!citizen || g_cfg.civilians)) {
        if (listed) why = "KNOCKED OUT (knockout takedown)";
        else if (g_cfg.otherTakedowns && ArmedBy(killer)) why = "KNOCKED OUT (knockout key, takedown without a knockout animation)";
    }
    if (why && !already) U32(pawn, PAWN_Bools6A0) |= BIT_DieUnconscious;
    if (why || already || (friendly && melee)) RememberSilent(pawn);
    if (g_cfg.logDeaths) {
        Log("%s %p died: killer %p%s, damage type %d -> %s", citizen ? "Civilian" : "NPC", pawn, killer,
            byPlayer ? " (player)" : "", type,
            why ? why : already ? "unconscious (already flagged)" :
            (friendly && melee) ? "unconscious (friendly, game rule)" :
            !byPlayer ? "dead (not the player)" : !melee ? "dead (not a takedown)" :
            "dead (normal takedown)");
    }
}

void __fastcall Hook_AIOnKilled(BYTE* pawn, void* edx, BYTE* killer, int damageType, int b, int x) {
    __try {
        Decide(pawn, killer, damageType, false);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
    reinterpret_cast<OnKilledFn>(FN_AIOnKilled)(pawn, edx, killer, damageType, b, x);
}

void __fastcall Hook_CitizenOnKilled(BYTE* pawn, void* edx, BYTE* killer, int damageType, int b, int x) {
    __try {
        Decide(pawn, killer, damageType, true);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
    reinterpret_cast<OnKilledFn>(FN_AIOnKilled)(pawn, edx, killer, damageType, b, x);
}

bool OtherSplitPlayer(BYTE* sel);

// Selector +0x84: button actions. Logged for the melee button only.
// In a networked session this also sees the other player's (synced) presses; Key mode is off there anyway.
// In split screen only player 1's melee press cancels the knockout (the key is player 1's).
void __fastcall Hook_SelAction(BYTE* sel, void* edx, int action) {
    bool other = false;
    if (action == ACT_PressB) {
        __try {
            other = OtherSplitPlayer(sel);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
            other = false;
        }
    }
    if (action == ACT_PressB && g_cfg.mode == Mode::Key && !Networked() && !other) {
        LONG seq = g_pressSeq;
        bool wasArmed = Armed();
        InterlockedExchange(&g_cancelSeq, seq);
        if (wasArmed && g_cfg.logActions) Log("Normal melee button pressed: knockout cancelled");
    }
    if (g_cfg.logActions && (action == ACT_PressB || action == ACT_ReleaseB))
        Log("Melee button: %s", action == ACT_PressB ? "PressB" : "ReleaseB");
    reinterpret_cast<SelActionFn>(FN_SelAction)(sel, edx, action);
}

extern BYTE* g_segReader;
void ReportSegregate();

// Selector +0x60: once per frame on the game thread. Sends the knockout key's melee press.
// Offline there is one player and one selector. In a networked session both players' selectors tick here,
// and a press sent from this PC would be input the other PC never gets, so nothing is sent there.
int g_injectStage = 0;  // 0 idle, 1 PressB sent (ReleaseB due)
ULONGLONG g_injectTick = 0;
BYTE* g_injectSel = nullptr;  // the selector that got the PressB (gets the ReleaseB too)
bool g_tickSeen = false;

// Split screen: two selectors tick offline. The key belongs to player 1 only.
bool OtherSplitPlayer(BYTE* sel) {
    BYTE* eng = reinterpret_cast<BYTE* (__cdecl*)()>(FN_GetEngine)();
    if (!eng || !(U32(eng, ENG_Flags) & 0x100)) return false;
    DWORD pc = reinterpret_cast<DWORD(__fastcall*)(BYTE*, void*)>(FN_LocalController)(eng, nullptr);
    return pc && U32(sel, SEL_Controller) != pc;
}

int __fastcall Hook_SelTick(BYTE* sel, void* edx, int arg) {
    if (!g_tickSeen) {
        g_tickSeen = true;
        Log("Action selector running (%p)", sel);
        if (g_cfg.segregate && !g_segReader) Log("SegregateAnimations: MoveMgr.bin was not loaded through the hook");
        else if (g_segReader) ReportSegregate();
    }
    __try {
        ULONGLONG now = GetTickCount64();
        if (Networked()) {
            InterlockedExchange(&g_pressPending, 0);
            g_injectStage = 0;
        } else if (g_injectStage == 1 && sel == g_injectSel && now - g_injectTick >= 60) {
            g_injectStage = 0;
            reinterpret_cast<SelActionFn>(FN_SelAction)(sel, edx, ACT_ReleaseB);
        } else if (g_injectStage == 0 && g_pressPending && !OtherSplitPlayer(sel) && InterlockedExchange(&g_pressPending, 0)) {
            if (g_cfg.logActions) Log("Knockout key: sending melee press");
            reinterpret_cast<SelActionFn>(FN_SelAction)(sel, edx, ACT_PressB);
            g_injectStage = 1;
            g_injectTick = now;
            g_injectSel = sel;
        } else if (g_injectStage == 1 && now - g_injectTick >= 1000) {
            g_injectStage = 0;  // that selector is gone (map change): drop the pending ReleaseB
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        g_injectStage = 0;
    }
    return reinterpret_cast<SelTickFn>(FN_SelTick)(sel, edx, arg);
}

// ---------------------------------------------------------------------------------------------
// Knockout noise: takedown sound events reach fewer guards when the victim is being knocked out.
// ---------------------------------------------------------------------------------------------
using BroadcastFn = void(__cdecl*)(int* ev, int a, int b, int c);

bool IsNoiseEvent(int type) {
    return type == EV_H2HDeath || type == EV_ShieldDeath || type == EV_Grab || type == EV_Struggling ||
           type == EV_BodyFall;
}

bool IsKnockoutVictim(BYTE* victim, int type) {
    if (!victim || IsPlayerPawn(victim)) return false;
    DWORD vt = U32(victim, 0);
    bool citizen = vt == VT_CitizenPawn;
    if (vt != VT_AIPawn && !citizen) return false;
    if (citizen && !g_cfg.civilians) return false;
    if (IsKoListed(victim)) return true;                                   // committed knockout takedown
    if (U32(victim, PAWN_Bools6A0) & BIT_DieUnconscious) return true;      // already knocked out (body fall)
    if (reinterpret_cast<IsNonLethalFn>(FN_IsNonLethal)(victim, nullptr)) return true;  // game's own (Police)
    return type == EV_Grab && ArmedNear(victim);  // the knockout key started this takedown (the grab can come first)
}

int g_noiseLogged = 0;
void* g_noiseNext[_countof(kNoiseSites)];  // per site: the game's broadcast, or a hook another mod put there

// Site i's hook (each site has its own thunk below, so the chain never depends on return addresses).
__declspec(noinline) void Broadcast(int i, int* ev, int a, int b, int c) {
    void* next = g_noiseNext[i] ? g_noiseNext[i] : reinterpret_cast<void*>(FN_Broadcast);
    float saved[kSoldierClasses];
    float* rows[kSoldierClasses] = {};
    bool scaled = false;
    __try {
        int type = ev[0];
        if (g_cfg.knockoutNoise != 100 && IsNoiseEvent(type) && IsKnockoutVictim(reinterpret_cast<BYTE*>(ev[5]), type)) {
            BYTE* aim = reinterpret_cast<GetAIManagerFn>(FN_GetAIManager)();
            if (aim) {
                BYTE* base = *reinterpret_cast<BYTE**>(aim + AIM_Diversions);
                int count = *reinterpret_cast<int*>(aim + AIM_DiversionCount);
                float k = g_cfg.knockoutNoise / 100.0f;
                for (int cls = 0; cls < kSoldierClasses; ++cls) {
                    int idx = cls * 256 + type;
                    if (!base || idx >= count) continue;
                    float* r = reinterpret_cast<float*>(base + idx * ROW_Size + ROW_Range);
                    if (!(*r > 0.0f && *r < 1.0e9f)) continue;
                    rows[cls] = r;
                    saved[cls] = *r;
                    *r *= k;
                    scaled = true;
                }
                if (scaled && g_cfg.logActions && g_noiseLogged < 200) {
                    ++g_noiseLogged;
                    Log("Knockout noise: event 0x%X from %p heard at %d%% range (%.0f -> %.0f)", type, (void*)ev[5],
                        g_cfg.knockoutNoise, rows[0] ? saved[0] : 0.0f, rows[0] ? *rows[0] : 0.0f);
                }
            }
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
    reinterpret_cast<BroadcastFn>(next)(ev, a, b, c);
    if (scaled) {
        __try {
            for (int cls = 0; cls < kSoldierClasses; ++cls)
                if (rows[cls]) *rows[cls] = saved[cls];
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
    }
}

template <int I>
void __cdecl Hook_BroadcastAt(int* ev, int a, int b, int c) {
    Broadcast(I, ev, a, b, c);
}
const BroadcastFn kNoiseHooks[] = {&Hook_BroadcastAt<0>, &Hook_BroadcastAt<1>, &Hook_BroadcastAt<2>,
                                   &Hook_BroadcastAt<3>, &Hook_BroadcastAt<4>, &Hook_BroadcastAt<5>,
                                   &Hook_BroadcastAt<6>};
static_assert(_countof(kNoiseHooks) == _countof(kNoiseSites), "one hook per noise site");

// ---------------------------------------------------------------------------------------------
// NoDeathRattle: the dying voice line (ONO_DIE, ONO_DIE_ST, ONO_LBRE) is refused for guards and civilians
// that went down unconscious. It is requested at death by the dying behaviors (0x4C2717 from 0x60862C /
// 0x68FE82, UB_*_Default +0x78 0x68FF8A) through bark manager +0x5C. The mod chains whatever that slot
// holds.
// ---------------------------------------------------------------------------------------------
struct FStr {
    void* data;
    int num;
    int max;
};
using BarkFn = int(__fastcall*)(BYTE* mgr, void*, BYTE* pawn, FStr key, int a5, int a6, int a7, int a8, int a9);
using BarkFailedFn = void(__fastcall*)(BYTE* pawn, void*, FStr* key, int, int, int);
using FStrFreeFn = void(__fastcall*)(FStr*, void*);

BarkFn g_barkNext = nullptr;
int g_rattleLogged = 0;

void KeyText(const FStr& s, char* out, size_t n) {
    out[0] = 0;
    auto data = static_cast<const BYTE*>(s.data);
    if (!data || s.num <= 0) return;
    bool wide = s.num > 1 && data[1] == 0;
    size_t i = 0;
    for (; i + 1 < n && (int)i < s.num; ++i) {
        unsigned c = wide ? reinterpret_cast<const wchar_t*>(data)[i] : data[i];
        if (!c) break;
        out[i] = c < 128 ? static_cast<char>(c) : '?';
    }
    out[i] = 0;
}

bool IsDeathKey(const char* k) {
    return _stricmp(k, "ONO_DIE") == 0 || _stricmp(k, "ONO_DIE_ST") == 0 || _stricmp(k, "ONO_LBRE") == 0;
}

bool IsKnockedOut(BYTE* pawn) {
    if (!pawn || IsPlayerPawn(pawn)) return false;
    DWORD vt = U32(pawn, 0);
    if (vt != VT_AIPawn && vt != VT_CitizenPawn) return false;
    return (U32(pawn, PAWN_Bools6A0) & BIT_DieUnconscious) != 0 || IsSilent(pawn);
}

int __fastcall Hook_BarkRequest(BYTE* mgr, void* edx, BYTE* pawn, FStr key, int a5, int a6, int a7, int a8, int a9) {
    bool mute = false;
    char k[32] = "";
    __try {
        if (g_cfg.noDeathRattle && pawn && key.data && key.num > 0) {
            KeyText(key, k, sizeof(k));
            mute = IsDeathKey(k) && IsKnockedOut(pawn);
        }
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        mute = false;
    }
    if (mute) {
        // Same as the game's own refusal: tell the pawn the bark failed, free the key, return no entry.
        __try {
            DWORD fn = (*reinterpret_cast<DWORD**>(pawn))[PAWN_VSLOT_BarkFailed / 4];
            reinterpret_cast<BarkFailedFn>(fn)(pawn, nullptr, &key, 0, a9, 0);
        } __except (EXCEPTION_EXECUTE_HANDLER) {
        }
        reinterpret_cast<FStrFreeFn>(FN_FStringFree)(&key, nullptr);
        if (g_cfg.logActions && g_rattleLogged < 200) {
            ++g_rattleLogged;
            Log("Death rattle %s of knocked-out %p muted", k, pawn);
        }
        return 0;
    }
    return g_barkNext(mgr, edx, pawn, key, a5, a6, a7, a8, a9);
}

// ---------------------------------------------------------------------------------------------
// SegregateAnimations: patch the takedown clip ranges while the game reads Animations\MoveMgr.bin.
// The game's reader keeps working as before; it gets a private copy of its vtable with Serialize
// replaced, which fixes up the 16 McIF ranges as the bytes stream past (each byte checked first).
// ---------------------------------------------------------------------------------------------
using CreateReaderFn = BYTE*(__fastcall*)(BYTE* fm, void*, const char* path, int flags, void* err, int bufSize);
using SerializeFn = void(__fastcall*)(BYTE* ar, void*, void* data, int len);
using ArIntFn = int(__fastcall*)(BYTE* ar, void*);

DWORD g_arVtCopy[256];
BYTE* g_segReader = nullptr;
SerializeFn g_arSerialize = nullptr;
ArIntFn g_arTell = nullptr;
BYTE g_segNew[_countof(kSegregate)][8];
BYTE g_segOld[_countof(kSegregate)][8];
int g_segBytesPatched = 0, g_segBytesMismatch = 0;
bool g_segReported = false;

void PutBE(BYTE* p, float f) {
    DWORD v;
    memcpy(&v, &f, 4);
    p[0] = (BYTE)(v >> 24); p[1] = (BYTE)(v >> 16); p[2] = (BYTE)(v >> 8); p[3] = (BYTE)v;
}

void PrepareSegregate() {
    for (size_t i = 0; i < _countof(kSegregate); ++i) {
        PutBE(g_segOld[i], kSegregate[i].omin);
        PutBE(g_segOld[i] + 4, kSegregate[i].omax);
        PutBE(g_segNew[i], kSegregate[i].nmin);
        PutBE(g_segNew[i] + 4, kSegregate[i].nmax);
    }
}

void ReportSegregate() {
    if (g_segReported) return;
    g_segReported = true;
    const int total = (int)_countof(kSegregate) * 8;
    if (g_segBytesMismatch)
        Log("SegregateAnimations: MoveMgr.bin differs from the expected file (%d bytes unexpected); %d of %d bytes patched",
            g_segBytesMismatch, g_segBytesPatched, total);
    else
        Log("SegregateAnimations: %d of %d bytes patched; knockouts use knockout clips only", g_segBytesPatched, total);
}

void __fastcall Hook_ArSerialize(BYTE* ar, void* edx, void* data, int len) {
    int pos = -1;
    __try {
        pos = g_arTell(ar, edx);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        pos = -1;
    }
    g_arSerialize(ar, edx, data, len);
    if (pos < 0 || len <= 0) return;
    __try {
        BYTE* buf = static_cast<BYTE*>(data);
        for (size_t i = 0; i < _countof(kSegregate); ++i) {
            DWORD off = kSegregate[i].off + 12;  // the two floats after "McIF", the hash and a count
            for (int k = 0; k < 8; ++k) {
                long long at = (long long)off + k - pos;
                if (at < 0 || at >= len) continue;
                if (buf[at] == g_segOld[i][k]) {
                    buf[at] = g_segNew[i][k];
                    ++g_segBytesPatched;
                } else if (buf[at] != g_segNew[i][k]) {
                    ++g_segBytesMismatch;
                }
            }
        }
        if ((DWORD)pos + (DWORD)len >= MOVEMGR_Size) ReportSegregate();
    } __except (EXCEPTION_EXECUTE_HANDLER) {
    }
}

BYTE* __stdcall Hook_MoveMgrOpen(const char* path, int flags, void* err, int bufSize) {
    BYTE* fm = *reinterpret_cast<BYTE**>(G_FileManager);
    auto create = reinterpret_cast<CreateReaderFn>(U32(reinterpret_cast<BYTE*>(U32(fm, 0)), 0x10));
    BYTE* reader = create(fm, nullptr, path, flags, err, bufSize);
    if (!reader || !g_cfg.segregate) return reader;
    __try {
        DWORD* vt = reinterpret_cast<DWORD*>(U32(reader, 0));
        int size = reinterpret_cast<ArIntFn>(vt[AR_TotalSize / 4])(reader, nullptr);
        if ((DWORD)size != MOVEMGR_Size) {
            Log("SegregateAnimations: %s is %d bytes, expected %lu; animations unchanged", path, size, MOVEMGR_Size);
            return reader;
        }
        memcpy(g_arVtCopy, vt, sizeof(g_arVtCopy));
        g_arSerialize = reinterpret_cast<SerializeFn>(vt[AR_Serialize / 4]);
        g_arTell = reinterpret_cast<ArIntFn>(vt[AR_Tell / 4]);
        g_arVtCopy[AR_Serialize / 4] = reinterpret_cast<DWORD>(&Hook_ArSerialize);
        g_segReader = reader;
        g_segBytesPatched = g_segBytesMismatch = 0;
        g_segReported = false;
        U32(reader, 0) = reinterpret_cast<DWORD>(g_arVtCopy);
        Log("SegregateAnimations: reading %s (%d bytes)", path, size);
    } __except (EXCEPTION_EXECUTE_HANDLER) {
        Log("SegregateAnimations: could not wrap the MoveMgr.bin reader; animations unchanged");
    }
    return reader;
}

// ---------------------------------------------------------------------------------------------
// Install
// ---------------------------------------------------------------------------------------------
struct Patch {
    DWORD vt;
    DWORD slot;
    DWORD expected;
    void* repl;
    const char* what;
};

bool PatchSlot(const Patch& p) {
    scc::PatchLock lock;
    auto slot = reinterpret_cast<DWORD*>(p.vt + p.slot);
    DWORD old;
    if (!VirtualProtect(slot, 4, PAGE_READWRITE, &old)) return false;
    *slot = reinterpret_cast<DWORD>(p.repl);
    VirtualProtect(slot, 4, old, &old);
    FlushInstructionCache(GetCurrentProcess(), slot, 4);
    return true;
}

bool WriteCode(DWORD va, const BYTE* bytes, size_t n) {
    DWORD old;
    if (!VirtualProtect(reinterpret_cast<void*>(va), n, PAGE_EXECUTE_READWRITE, &old)) return false;
    memcpy(reinterpret_cast<void*>(va), bytes, n);
    VirtualProtect(reinterpret_cast<void*>(va), n, old, &old);
    FlushInstructionCache(GetCurrentProcess(), reinterpret_cast<void*>(va), n);
    return true;
}

// Knockout noise: redirect the takedown sound senders. Optional; failure only disables this part.
// Tried once, when KnockoutNoise != 100 (at start-up or on a ConvictionReload); the hook reads the setting.
bool g_noiseTried = false;

void InstallNoise() {
    if (g_cfg.knockoutNoise == 100 || g_noiseTried) return;
    g_noiseTried = true;
    for (const Sig& s : kNoiseSigs) {
        if (!CheckBytes(s.va, s.hex)) {
            Log("Signature mismatch at %08lX (%s); KnockoutNoise disabled", s.va, s.what);
            return;
        }
    }
    // Each site calls the game's broadcast or a hook another mod put there; ChainCall5 keeps it in the chain.
    int done = 0, chained = 0;
    for (size_t i = 0; i < _countof(kNoiseSites); ++i) {
        void* next = nullptr;
        int r = scc::ChainCall5(kNoiseSites[i].call, FN_Broadcast, reinterpret_cast<void*>(kNoiseHooks[i]), &next);
        if (r <= 0) {
            Log("Noise site %08lX (%s) is not a broadcast call; left alone", kNoiseSites[i].call, kNoiseSites[i].what);
            continue;
        }
        if (r == 1) g_noiseNext[i] = next;
        ++done;
        if (g_noiseNext[i] != reinterpret_cast<void*>(FN_Broadcast)) ++chained;
    }
    Log("KnockoutNoise=%d%%: %d of %d takedown sound senders hooked (%d after a hook another mod put there)",
        g_cfg.knockoutNoise, done, (int)_countof(kNoiseSites), chained);
}

// NoDeathRattle: chain bark manager +0x5C (the game's Request, or another mod's hook in front of it).
// Tried once, when NoDeathRattle is on (at start-up or on a ConvictionReload); the hook reads the setting.
bool g_rattleTried = false;

void InstallRattle() {
    if (!g_cfg.noDeathRattle || g_rattleTried) return;
    g_rattleTried = true;
    for (const Sig& s : kRattleSigs) {
        if (!CheckBytes(s.va, s.hex)) {
            Log("Signature mismatch at %08lX (%s); NoDeathRattle disabled", s.va, s.what);
            return;
        }
    }
    scc::PatchLock lock;  // read and write of the slot as one step against other mods doing the same
    DWORD cur = *reinterpret_cast<DWORD*>(VT_BarkManager + SLOT_BarkRequest);
    if (cur == reinterpret_cast<DWORD>(&Hook_BarkRequest)) return;
    HMODULE owner = nullptr;
    GetModuleHandleExA(GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS | GET_MODULE_HANDLE_EX_FLAG_UNCHANGED_REFCOUNT,
                       reinterpret_cast<LPCSTR>(cur), &owner);
    char who[MAX_PATH] = "?";
    if (owner) {
        GetModuleFileNameA(owner, who, MAX_PATH);
        if (const char* s = strrchr(who, '\\')) memmove(who, s + 1, strlen(s));
    }
    if (cur != FN_BarkRequest && (!owner || owner == GetModuleHandleA(nullptr))) {
        Log("Bark manager +0x5C holds %08lX (%s), expected %08lX; NoDeathRattle disabled", cur, who, FN_BarkRequest);
        return;
    }
    g_barkNext = reinterpret_cast<BarkFn>(cur);
    Patch p = {VT_BarkManager, SLOT_BarkRequest, cur, reinterpret_cast<void*>(&Hook_BarkRequest), "bark request"};
    if (PatchSlot(p))
        Log("NoDeathRattle: bark manager +0x5C hooked (in front of %s %08lX)",
            cur == FN_BarkRequest ? "the game's Request" : who, cur);
}

// SegregateAnimations: replace "mov ecx,[GFileManager]; push eax; call [esi+10h]" with
// "push eax; call Hook_MoveMgrOpen; nop x4" (same stack: path, flags, error, bufferSize).
void InstallSegregate() {
    if (!g_cfg.segregate) return;
    if (!CheckBytes(kGraphSig.va, kGraphSig.hex)) {
        Log("Signature mismatch at %08lX (%s); SegregateAnimations disabled", kGraphSig.va, kGraphSig.what);
        return;
    }
    PrepareSegregate();
    BYTE b[10] = {0x50, 0xE8, 0, 0, 0, 0, 0x90, 0x90, 0x90, 0x90};
    DWORD rel = reinterpret_cast<DWORD>(&Hook_MoveMgrOpen) - (kGraphSig.va + 6);
    memcpy(b + 2, &rel, 4);
    if (WriteCode(kGraphSig.va, b, sizeof(b)))
        Log("SegregateAnimations: MoveMgr.bin load hooked (%d clip ranges to rewrite)", (int)_countof(kSegregate));
}

bool Install() {
    if (GetModuleHandleA(nullptr) != reinterpret_cast<HMODULE>(0x400000)) {
        Log("Unexpected image base; disabled");
        return false;
    }
    const Patch patches[] = {
        {VT_AIPawn, SLOT_OnKilled, FN_AIOnKilled, reinterpret_cast<void*>(&Hook_AIOnKilled), "AEAIPawn OnKilled"},
        {VT_CitizenPawn, SLOT_OnKilled, FN_AIOnKilled, reinterpret_cast<void*>(&Hook_CitizenOnKilled), "AEAICitizenPawn OnKilled"},
        {VT_AIPawn, SLOT_IsNonLethal, FN_IsNonLethal, reinterpret_cast<void*>(&Hook_AIIsNonLethal), "AEAIPawn IsNonLethalTarget"},
        {VT_CitizenPawn, SLOT_IsNonLethal, FN_IsNonLethal, reinterpret_cast<void*>(&Hook_CitizenIsNonLethal), "AEAICitizenPawn IsNonLethalTarget"},
        {VT_Selector, SLOT_SelTick, FN_SelTick, reinterpret_cast<void*>(&Hook_SelTick), "UPlayerActionSelector tick"},
        {VT_Selector, SLOT_SelAction, FN_SelAction, reinterpret_cast<void*>(&Hook_SelAction), "UPlayerActionSelector OnAction"},
    };
    bool ok = true;
    for (const Sig& s : kSigs) {
        if (!CheckBytes(s.va, s.hex)) {
            Log("Signature mismatch at %08lX (%s)", s.va, s.what);
            ok = false;
        }
    }
    for (const Patch& p : patches) {
        DWORD cur = *reinterpret_cast<DWORD*>(p.vt + p.slot);
        if (cur != p.expected) {
            Log("vtable %08lX+%lX (%s) holds %08lX, expected %08lX", p.vt, p.slot, p.what, cur, p.expected);
            ok = false;
        }
    }
    if (!ok) return false;
    for (const Patch& p : patches) {
        if (!PatchSlot(p)) {
            Log("Could not patch %s", p.what);
            return false;
        }
    }
    return true;
}

const char* ModeName(Mode m) { return m == Mode::Always ? "Always" : m == Mode::Toggle ? "Toggle" : "Key"; }

bool g_inputStarted = false;

void StartInputThread() {
    if (g_inputStarted || g_cfg.mode == Mode::Always) return;
    g_inputStarted = true;
    g_pid = GetCurrentProcessId();
    HANDLE t = CreateThread(nullptr, 0, InputThread, nullptr, 0, nullptr);
    if (t) CloseHandle(t);
}

void LogSettings(const char* what) {
    Log("%s: Mode=%s Key=0x%X PadButton=0x%X ArmMs=%lu OtherTakedowns=%d Civilians=%d "
        "KnockoutNoise=%d SegregateAnimations=%d NoDeathRattle=%d", what,
        ModeName(g_cfg.mode), g_cfg.key, g_cfg.padButton, g_cfg.armMs, g_cfg.otherTakedowns, g_cfg.civilians,
        g_cfg.knockoutNoise, g_cfg.segregate, g_cfg.noDeathRattle);
}

bool g_installed = false;
bool g_segregateAtStart = true;  // SegregateAnimations only matters when MoveMgr.bin is read (start-up)

}  // namespace

BOOL APIENTRY DllMain(HMODULE module, DWORD reason, LPVOID) {
    if (reason != DLL_PROCESS_ATTACH) return TRUE;
    DisableThreadLibraryCalls(module);

    if (!IsGameProcess()) return TRUE;

    InitializeCriticalSection(&g_logLock);
    GetModuleFileNameA(module, g_dir, MAX_PATH);
    if (char* slash = strrchr(g_dir, '\\')) *slash = '\0';
    LoadConfig();
    if (g_cfg.log) {
        g_log = OpenLog(g_dir, "ConvictionNonLethal");
    }
    LogSettings("ConvictionNonLethal 4 loaded");
    g_segregateAtStart = g_cfg.segregate;
    if (!Install()) {
        Log("Unsupported game build; nothing was changed");
        return TRUE;
    }
    g_installed = true;
    scc::InstallLevelGen();
    g_levelTimeOk = CheckBytes(kNoiseSigs[1].va, kNoiseSigs[1].hex);
    if (!g_levelTimeOk) Log("AIManager accessor not found; knockout lists age by the PC clock");
    Log("Hooks installed");
    InstallNoise();
    InstallSegregate();
    InstallRattle();
    StartInputThread();
    return TRUE;
}

// Re-reads this mod's INI and applies every setting that can change while the game runs.
// Called by Conviction.Sync on the game thread, outside a running co-op match. Returns 1.
// SegregateAnimations (MoveMgr.bin is read once, at start-up) and Log (the log file is opened at
// start-up) are start-up only. LogDeaths / LogActions only gate lines in the open log.
extern "C" __declspec(dllexport) int __cdecl ConvictionReload() {
    if (!g_dir[0]) return 1;  // not loaded into the game
    bool log = g_cfg.log;
    Mode oldMode = g_cfg.mode;
    LoadConfig();
    g_cfg.log = log;
    if (g_cfg.mode != oldMode) {
        // A new mode starts clean: no toggle left on, no key press still arming a takedown.
        InterlockedExchange(&g_toggled, 0);
        InterlockedExchange(&g_pressPending, 0);
        InterlockedExchange(&g_pressSeq, 0);
        InterlockedExchange(&g_cancelSeq, 0);
        InterlockedExchange(&g_lastPress, 0);
    }
    // The hook that reads it only runs while the game reads MoveMgr.bin; keep the start-up value.
    g_cfg.segregate = g_segregateAtStart;
    LogSettings("Settings reloaded (Conviction.Sync)");
    if (!g_installed) return 1;
    InstallNoise();
    InstallRattle();
    StartInputThread();
    return 1;
}
