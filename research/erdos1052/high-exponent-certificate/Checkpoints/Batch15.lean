import Checkpoints.Batch14
import Guided

/-! Guided support-search checkpoints 120 through 127. -/

namespace OMA.FermatSupport46.Support.Cert

def s120 : List ℕ := [524287, 131071, 98047, 94207, 75181, 37591, 16381, 8191, 5503, 383, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs120 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d120 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s120 y0 2098650 → False := by
  refine chunk_soundScript C hs120 ?_ 78 0x336c0520ca0360db01905509101ea1b06c1b01484086c1b60290650d83600941842e436c0521b06c0004d0a50c0128c681b180d8004100a061b60290d80a4360d80481e014801321fa180251a90c0031090260290d80a4360db00350710d800db014800fa1da3ca1200d800410d800410d8606c012806d0c3004a01e40ca802e70db014801802501ba01cac05358 s120 y0 2098650 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s121 : List ℕ := [8191, 5503, 383, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs121 : List (List ℕ × List ℕ × ℕ) := [(s116, y0, 94208), (s119, y0, 74663), (s120, y0, 2098650)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d121 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s121 y0 9398 → False := by
  refine chunk_soundScript C hs121 ?_ 78 0x1a4c0520ca1a40980a42042f4340d80a436098302284e8098360290d836c0641542443a436090360290810d837800d41c4324360c36006a0fa1300db01480710f000006404a81a502ab04bb069304806c00d436c00d41c430d801a86c0379a01480710ad0c01281491ad025b000640213864784c1301484c1b480520ca1421f203480521306c05210232601e06d301483285087c8ae8cc8c980781b6c0520ca1421f22ba1b00db01486c003106d1010db014800fa0087c0fdc06db01486d80a436f00a419436d80a419430d80041012a2ca046e05b606fe036f00a419400b9009960a2e18ce007398 s121 y0 9398 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs121, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact d116 C
  · cases h; exact d119 C
  · cases h; exact d120 C

def s122 : List ℕ := [18793, 13183, 9397, 5503, 383, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs122 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d122 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s122 y0 54410 → False := by
  refine chunk_soundScript C hs122 ?_ 78 0x24090260290810982602919a402906501b06c0521b6006a1b00d801a819bc006a0e200628cc811d86c0643601800620284360d03022809036029181830c1b00d301480d801a8003e457434813014800294076860094019f8044300a6e0d3613a61b0008202cec2fec2601b06d801a807d01c21b06c06415406009408c8029b09806c06436c00d4008902321b0c00174010b8 s122 y0 54410 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s123 : List ℕ := [5503, 383, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs123 : List (List ℕ × List ℕ × ℕ) := [(s112, y0, 210944), (s113, y0, 94208), (s121, y0, 9398), (s122, y0, 54410)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d123 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s123 y0 7622 → False := by
  refine chunk_soundScript C hs123 ?_ 78 0x1204800d434c002086c000032025450400d304c0521021300db014879b0190550910cd1611c501b06db01480710db01480d800621b0190d806c00d4264013503ba04fe06d61b6c05201c4360db01487805217a0360002681a90052601abc038386900a434090060510c36006a1b01486c1b014809806c00208600940828600940111819b820f80d8360290180c80e100bd6203e0084188678 s123 y0 7622 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs123, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · cases h; exact d112 C
  · cases h; exact d113 C
  · cases h; exact d121 C
  · cases h; exact d122 C

def s124 : List ℕ := [18793, 16381, 13183, 9397, 8191, 383, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs124 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d124 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s124 y0 58965 → False := by
  refine chunk_soundScript C hs124 ?_ 78 0x6c18260db01483287805222a130780521e01486c1a0680520260d80a40468a480da003509001a84c0360d80a404686c00d455406900a4260d80a4204360d80c86c05215a1b4006a1b004a0c21b00d034029098360320aa15a1a60010400950045e1802502f70437057b0da000821b001b600026809502220724046980b8301af61d261b00da014800fa03b436c0521b004a01b40868 s124 y0 58965 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s125 : List ℕ := [18793, 16381, 15823, 9397, 8191, 383, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs125 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d125 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s125 y0 67533 → False := by
  refine chunk_soundScript C hs125 ?_ 78 0xd8369801a8388568cd300350710d300350db06d80a41942f406d80a4360d806f001a801121da28a1b00d866d80a41942840111030200e5c136c162c19dc360d300350710db00350db602906501b000c403c816102030c3c006a1b6c0521b06db6029001f40628808ac8f680c012802970db0191866c18114360c260d80a40099003e4544301a60290004480e90064e06fe08260023b840385a78 s125 y0 67533 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s126 : List ℕ := [9397, 8191, 383, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs126 : List (List ℕ × List ℕ × ℕ) := [(s124, y0, 58965), (s125, y0, 67533)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d126 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s126 y0 9398 → False := by
  refine chunk_soundScript C hs126 ?_ 78 0xdb4c052003e85c865800410c0000941e449436c0a06045002d436c05200003218a1b001b4c0520ca1b6d80a419428406db01486c186009403c8688b286d80a40600943140a5c0efc36f00a419406f00c86c064006d01fa1b019001b40f086c064006d006ce1b6c0521b780520ca14226a0360d80250c01286d80a4007d02da1b0190c01280b50056e18025009a61b619b004a01b42a4404060320674079586c0020880d891f8 s126 y0 9398 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs126, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d124 C
  · cases h; exact d125 C

def s127 : List ℕ := [383, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs127 : List (List ℕ × List ℕ × ℕ) := [(s123, y0, 7622), (s126, y0, 9398)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d127 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s127 y0 2296 → False := by
  refine chunk_soundScript C hs127 ?_ 78 0x120480521206c0521021a4029090240c08a13a1a4006a1200d301480710d51750005e61204c0521b079a6029065000628808690304c13014840800464360d3014832800384099c0ffc12fc06d834c0520ca000e1090200900600ba1b00013436c012806d016a0092c01d981ff86da60290650a1098360d301483285e8481301484c13014840869801a86f0004107d0dbc029001f43cd802500da02d407e8f2819986d801a86d8004107d0db6029001f436d80c800da02d407e8f286d8360d80a420436436001040c8827984e985938481301484c1b01484080db60290650db0c032004480d1035a00c9c07d98 s127 y0 2296 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs127, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d123 C
  · cases h; exact d126 C

end OMA.FermatSupport46.Support.Cert
