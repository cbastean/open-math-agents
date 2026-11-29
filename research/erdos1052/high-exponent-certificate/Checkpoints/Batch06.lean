import Checkpoints.Batch05
import Guided

/-! Guided support-search checkpoints 48 through 55. -/

namespace OMA.FermatSupport46.Support.Cert

def s48 : List ℕ := [372871, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs48 : List (List ℕ × List ℕ × ℕ) := [(s47, y0, 3262455)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d48 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s48 y0 372872 → False := by
  refine chunk_soundScript C hs48 ?_ 78 0xd836900a4007d0b90db003507119806818361808a0314360c301906100344360c1a402901834805201c44b424002400104360d80a400d836c1a06c052102007889686d836980a4260d80a4204012d1690076426000268029f008de0a8e0c6e004178cd8025061002d42dec30d83602900264360c1b060450034436c052003e8003205ae1b6009403686c06406db01483286d80a43601a60290da60290650a1005340de812980069600fdc02758 s48 y0 372872 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs48, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d47 C

def s49 : List ℕ := [407221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs49 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d49 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s49 y0 407222 → False := by
  refine chunk_soundScript C hs49 ?_ 78 0x240c1b01486c0521b6006a1b00d8360d80a4360290d9005246b436c012806d0a90c66c052036c0521b004a1802501821b004a01b40fe802ab0c0031006de186c036c0521b69801a801120344360c36006a0fa1b60290d8360c66c0128308016a04245846e4360d80250c01280c10db01901b004a18025018205740d2817782bd800d4e01ffc04578092f0c012809e710f70d83061b00db01480c01280d10282065430c36c052003e80d1024a12060c0378052303c02919b6c0520ca1421ba07c43000c4017d834b8 s49 y0 407222 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s50 : List ℕ := [1048573, 524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs50 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d50 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s50 y0 1048574 → False := by
  refine chunk_soundScript C hs50 ?_ 78 0x681a040450c30360d80a436c0521b06180d423436c0521b061802506d0c515902ab0db6009418427436411cc3408330604501b60290d830c064184360d83600188368628026a043e1b06c05218068103068180606d0db040450c1b0148601b060c34c05201c42e43601a602900e21b06c0520234644301b06c06415400c51191836001043004a03a4360f002506100344032d83db80da00350db00350710db00350d80250611010180c802a3017d60337c07f588778 s50 y0 1048574 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s51 : List ℕ := [524287, 524221, 262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs51 : List (List ℕ × List ℕ × ℕ) := [(s50, y0, 1048574)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d51 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s51 y0 780288 → False := by
  refine chunk_soundScript C hs51 ?_ 78 0xd0206c1b06c052102183d43401b06d80a43780520ca1f22a236a0036db014832850861802500f230a1b0601b60290d836c00d41c4378012806d0c30db01900c2005a810902ba0090c0d2c0fbc3601b6c05201c43c018006202840c48f686c1a00c0641f4360094184069000410c240900a460003044243600260d80a4360d80c82a856869001a8698004107d11d000b0c360c064008903fb00181c03e1874d8 s51 y0 780288 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs51, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d50 C

def s52 : List ℕ := [262111, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs52 : List (List ℕ × List ℕ × ℕ) := [(s51, y0, 780288)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d52 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s52 y0 451104 → False := by
  refine chunk_soundScript C hs52 ?_ 78 0xd03048181146060d22029041021b01486812048052102743602914d0d8360290810c240900a4204360290d006c1b01484086db06c186c00d41f43544b45a46940aec106c36098060510a90d836d80a41942843e4266c360900a4606d201483286c0521f21b01484c05206601b00350d8360290d8025061004a47c430db0190550d830db014800fa18a1b00d300013404a8105025303230d8319b014800fa034409a826f83a584ff8 s52 y0 451104 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs52, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d51 C

def s53 : List ℕ := [372871, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs53 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d53 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s53 y0 372872 → False := by
  refine chunk_soundScript C hs53 ?_ 78 0x6d80a4306d80a43780520ca1e6d801a83885686c1b06c0360d80a40468788a48d0815d86d80a4360d8360db01483285e88a8b68101831986c1bc0290650d8360c3c006a0fa1aa1e0190d80c86c003100f21fa30218481b014808d0d8306d801a86c01283088087806436006a1b00350db01486c06422081800790fd006a40181825b86980a404980a42c048240290810d901206c0521b06c0521a6029098360290811151c5005060022986980a406d301483280ad005940351865587e388618 s53 y0 372872 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s54 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs54 : List (List ℕ × List ℕ × ℕ) := [(s41, y0, 484792), (s43, y0, 407222), (s44, y0, 780288), (s46, y0, 780288), (s48, y0, 372872), (s49, y0, 407222), (s52, y0, 451104), (s53, y0, 372872)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d54 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s54 y0 196584 → False := by
  refine chunk_soundScript C hs54 ?_ 78 0x3409201483284081a40290d8240c08a13a1b60290650d036029090306c1301484087a8d284c1b40290650bd0de014832828d86d8240980a4204364454360c1b04c1b014840860db01486c1e01484088a86980a4360d80a42044540dfc100c0009006c18c0320c21721b00d830c06418400d1135028300000c1c360d8260290810db0148328601b06c1861b06c052186980a4038861b6029000448688dc80050600b9c01a581d9820d82338cf00250d8063360290d802500da04340b081d1004de05761b6c0520ca1b6c00d41c42b436c0641542440c0094036816d80d80c800da152000c86af8 s54 y0 196584 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs54, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h
  · cases h; exact d41 C
  · cases h; exact d43 C
  · cases h; exact d44 C
  · cases h; exact d46 C
  · cases h; exact d48 C
  · cases h; exact d49 C
  · cases h; exact d52 C
  · cases h; exact d53 C

def s55 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs55 : List (List ℕ × List ℕ × ℕ) := [(s38, y0, 262112), (s39, y0, 407222), (s54, y0, 196584)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d55 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s55 y0 162948 → False := by
  refine chunk_soundScript C hs55 ?_ 78 0x6c03c033602901b60290d80250c01280c10c01281b50d260290f36980a4194284374464003a20086c025d8600188059b060f0db06980a419400d50d8360290d834805203c001043844e4002030d80250d80009a03a411ac360d800620da0360db0148328cd86980a4007d003740928b08004ce00e0c3b0c06c1806d801a807d00454360010470434c0521b0780521e6db01483285086e86c064360d80250d8004101ba18025032a043606e608661b60290c3004a01e436032003681b50db06c01286c002080dd02820624043f8 s55 y0 162948 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs55, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact d38 C
  · cases h; exact d39 C
  · cases h; exact d54 C

end OMA.FermatSupport46.Support.Cert
