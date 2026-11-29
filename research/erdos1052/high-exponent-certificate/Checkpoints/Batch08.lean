import Checkpoints.Batch07
import Guided

/-! Guided support-search checkpoints 64 through 71. -/

namespace OMA.FermatSupport46.Support.Cert

def s64 : List ℕ := [5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs64 : List (List ℕ × List ℕ × ℕ) := [(s61, y0, 54801), (s63, y0, 9888)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d64 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s64 y0 7126 → False := by
  refine chunk_soundScript C hs64 ?_ 78 0x983602901b6c052003e80c5031a1b06980a4360290bd0d80a404c006c0004d0192009fc26090360290810d3000820fa02601b004a01b406e802ab0006436c1011466c3360320aa1221d224a1b060d83c0290f036009403686286c05239a1307805218360180c36c180c807d018a04640bc86c183000f200a4c0dbc360c06434018025012a18025032a0f661b60320aa005486032130601b60290da00350710d8340180250890d830601b06db000820224314013503ba12040003481c382658c0018860320183c089f8 s64 y0 7126 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs64, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d61 C
  · cases h; exact d63 C

def s65 : List ℕ := [1048447, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs65 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d65 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s65 y0 11833222 → False := by
  refine chunk_soundScript C hs65 ?_ 78 0x220818240c1818436c0520ca1a60290d8360290810d836d80a4038856882812584810360290d8306c05213a1b06c348052003e801ba04945f40c5c360d80a430d8360d80c82a8568023a2ca186d80041011203743004a06ee1b078052180c84c1100d8200510b501b001b061b019001b42d4012503421b06d80a406009406881350db01480d802500da046402d186d8240980a4204001fa051404158 s65 y0 11833222 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s66 : List ℕ := [1048573, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs66 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d66 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s66 y0 23634389 → False := by
  refine chunk_soundScript C hs66 ?_ 78 0x11040c18340812040450c1aa1b06c1811427436c0521b06c181142744c43c19b6c05201c42b43a4504240c183609001a86c01283088e8cd3001b06d80a419400d500574664754360c360d80250610034409286009474416cc360c1200c180c84c86c06436c052060d801a86c03004a11200a681f9027f0f36980a4007d0b90043430d80250c360c0643601802518003101ea06847a400293005ee08fe1802504800c003a84bf8 s66 y0 23634389 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s67 : List ℕ := [1572607, 524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs67 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d67 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s67 y0 2485012 → False := by
  refine chunk_soundScript C hs67 ?_ 78 0x1a402901a0481811405486818348052183060b90186980a403886d80a406c0360c36032003685a84c006009405081e9004b606161b6c012806d016a03f4029d806bf0d0320c18184360290d0306818303086a86830306c10360290d80a43d436c0520ca1a060d80a4360c1b602900e2180251390207045f01a602901b078003106d0d300013436c00d400891410237000bfc05038 s67 y0 2485012 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s68 : List ℕ := [524287, 131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs68 : List (List ℕ × List ℕ × ℕ) := [(s67, y0, 2485012)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d68 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s68 y0 1048574 → False := by
  refine chunk_soundScript C hs68 ?_ 78 0x90260290983c0320aa15a0360c36c06415404e87286c036c0521b60290d836c064006d016a21a3420090c6cc0521b06c1802501121c2336009418424000268125005ae0b9601d4c00190db0148481b01486c1b01484089886c1b60290650db01486c1b00d8004101622121b019001b4012381a18098300f0360290d8360290f0361b004a01b406087e8aa86c1861b004a01b4060811516d03a3046300142c05538 s68 y0 1048574 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs68, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d67 C

def s69 : List ℕ := [131071, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs69 : List (List ℕ × List ℕ × ℕ) := [(s65, y0, 11833222), (s66, y0, 23634389), (s68, y0, 1048574)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d69 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s69 y0 339484 → False := by
  refine chunk_soundScript C hs69 ?_ 78 0x4c1b01486c064154360db00350710db602900e21b602901b004a18006203345b4092c3601b06186c00d404486881350d80c86c0360db003507100384514069801a86c03601a60010436c00d400890c3004a01e40f48025b02cf000e5c02db83c7858f8c1b061b00082112007c86900a400d836006a1a60010436c052003e813503fa00adc02218000128003202d43480521206c0521020360c012878002080f90903602901b00082042401c78 s69 y0 339484 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs69, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact d65 C
  · cases h; exact d66 C
  · cases h; exact d68 C

def s70 : List ℕ := [210943, 37591, 8191, 6143, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs70 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d70 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s70 y0 210944 → False := by
  refine chunk_soundScript C hs70 ?_ 78 0xb0360db01483286c1b01486d80a4360321b600940368548968e0813981b786d80a4360db004a01b42a436c06403086d800410112300251a902db037f0d83602901a00c120400a21204018360c002e87c8cc330148481811406c064006d09006c003100f21b00082130001340ea86d80a406c1b01480d802500da04d40f0805bf010061b04800d430c1b0008214a00bc860094056b8 s70 y0 210944 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s71 : List ℕ := [8191, 6143, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs71 : List (List ℕ × List ℕ × ℕ) := [(s69, y0, 339484), (s70, y0, 210944)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d71 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s71 y0 26898 → False := by
  refine chunk_soundScript C hs71 ?_ 78 0x1120408a1a20408a10211040c8204c05213a1a040d02060610d502170910148481034c05218360290d914d1e10f02601306d00a41942f42601a40290db01483287c8ae8157818b809036900a4194305e86c0521b06c1b060450db0148328988680306d80a4360290d8360290db019001b42a456436c002086c006c1b00082029409081d9044f04df0db60290650c30de019001b405a8481b01480d836c002083e801da06d4017781a382138585800006406938 s71 y0 26898 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs71, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d69 C
  · cases h; exact d70 C

end OMA.FermatSupport46.Support.Cert
