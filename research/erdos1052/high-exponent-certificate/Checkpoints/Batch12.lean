import Checkpoints.Batch11
import Guided

/-! Guided support-search checkpoints 96 through 103. -/

namespace OMA.FermatSupport46.Support.Cert

def s96 : List ℕ := [9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs96 : List (List ℕ × List ℕ × ℕ) := [(s92, y0, 413490), (s93, y0, 294427), (s95, y0, 33024)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d96 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s96 y0 13184 → False := by
  refine chunk_soundScript C hs96 ?_ 78 0x340818304c00d4049301483280d206c0521021200f066d830983602900264076815103323aa045e0546073e1b619b60290650a10f903002519500064001900dd63301900c201f4c240900a4360c064340c1200350a91490db00350710d82601b602900e21aa25a1b0190db6029065018025021a0674260f00a400990d8360320aa0348052036c0521b060094044812903aa00b2c04cf8 s96 y0 13184 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs96, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact d92 C
  · cases h; exact d93 C
  · cases h; exact d95 C

def s97 : List ℕ := [524287, 262111, 131071, 11743, 9887, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs97 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d97 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s97 y0 3254560 → False := by
  refine chunk_soundScript C hs97 ?_ 78 0x6c1b01486c1b60290650bd0d8360d80c82a8568828d81b06c0521021b06c0521b06c0301901121c23221b0190c36001880790c10c360002686009407a813582a180d806c1b014808d0d00009a12040900a434081301484e86805212060450d8360290c1a6006a0e227a02601b000821b6001040448600940de805a70d8048036006a0294061802500f2072404ab8 s97 y0 3254560 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s98 : List ℕ := [9887, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs98 : List (List ℕ × List ℕ × ℕ) := [(s97, y0, 3254560)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d98 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s98 y0 10120 → False := by
  refine chunk_soundScript C hs98 ?_ 78 0x1b60290132006a1b0148098300d006db01480710db01480710d80c869001a809806c1b6029065019204e479406d80c800da02d43603218698004101121a200b68050300d361802500ede0202c049586c1836c0523360290650d8360290811a90d834c0521b06c1b01484086c86c1b06c03601b0190900009a03740a681bd0217027f042b19b60010436032066c0128308016a05440105812b86c036c00d4008900064360c1a4006a1b01486480d2000820360d80c82a801b00082050401038039b00a360322c07798 s98 y0 10120 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs98, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d97 C

def s99 : List ℕ := [33023, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs99 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d99 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s99 y0 115431 → False := by
  refine chunk_soundScript C hs99 ?_ 78 0x49301483280db00d0240808a02a4434301b06090061b6009418405487886c0004d1d10186c1b00350982602901b06c01283080c50db004a01b43603201840a2817b86c00208043f0094601cfc1e8c24ac36c0523030d801a8633602900e2186d802506101521b0001340bc8131861b00902402901b06f00a41940603204740f280257005760c2e0240d00a406c00d404c034c00d403e801f2008cc04af8 s99 y0 115431 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s100 : List ℕ := [1048573, 1048447, 524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs100 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d100 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s100 y0 1112824 → False := by
  refine chunk_soundScript C hs100 ?_ 78 0xd03060d83060610d8360c08a13a1a060c18340c1836006a1b00351290d83061b000821b000821f22da06e63360094184274360c18306c00d434181b0190550d800410c00310d80041020b0d8306c002080c10d830190c36009403685a861b60010404486886c06430d806980a406c1b014808d0051436c0520360d80c82a80b9005c401ab81d78008b6186186d80a4038801a204940bc86900a4300029404bb86009407178 s100 y0 1112824 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s101 : List ℕ := [524287, 131071, 37591, 13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs101 : List (List ℕ × List ℕ × ℕ) := [(s100, y0, 1112824)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d101 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s101 y0 528384 → False := by
  refine chunk_soundScript C hs101 ?_ 78 0x6c0340d8302286018a1a06c1811430481b01484086c18340d00a4304e86c0521b06c1b01484086c81398003208c61206c05203c0321b004a0c21b00db01480d801a801da180251a5000b4c36c00d436c002083e86c036c064154360c01283e802aa1b60320aa0054814980db40010400950d80041029a0160c257c360d83602908101b06c1b600026844870802a21b602901b001b600104360010436009403681950042600b3c02bf8 s101 y0 528384 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs101, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d100 C

def s102 : List ℕ := [13183, 11743, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs102 : List (List ℕ × List ℕ × ℕ) := [(s101, y0, 528384)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d102 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s102 y0 33024 → False := by
  refine chunk_soundScript C hs102 ?_ 78 0x12041202040c2102044181040c8104405210206a860c3721301487805209068052130609201486980a419434c0520ca31a040605861b6980a419428437464c03c0d8681a014808d0d51111691cd00088c34c1301484086d80c86980a4360d8360290810d916d1f101b0001340161803cb0d0360c08a130148681b060c0c21b060db01486c0521b01488a8c48781b6c064006d016a1e229207d61300350db6c00d41c42b4361a602900e21721ea1b602906501b6029001f42e430d80c8c1b019001b42d406c012806d03da0090c340d00a4306818240c1818436009418459436c01283084e80062e025ac079b8 s102 y0 33024 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs102, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d101 C

def s103 : List ℕ := [524287, 131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs103 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d103 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s103 y0 528384 → False := by
  refine chunk_soundScript C hs103 ?_ 78 0x6d00a4068120604501521a602901b07805202344b430db6c0520ca14203a436de01483285080d806c1b004a0c200688141025b03cb0de00350d300350c360f066db01480710ad0e91410db0190550db000c403c86d301480710d836c012806d016a04640101803030c36c002080890d301480d80250c01280c102da009ec034b8087b0d836c0520ca1b06d836c0520ca03c001040a28c086d800f00041017a1b06c012806d0db0008202240c481598265800bbe03bec07db88338 s103 y0 528384 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

end OMA.FermatSupport46.Support.Cert
