import Checkpoints.Batch19
import Guided

/-! Guided support-search checkpoints 160 through 164. -/

namespace OMA.FermatSupport46.Support.Cert

def s160 : List ℕ := [823, 151, 127, 103, 47, 43, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs160 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d160 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s160 y0 1472 → False := by
  refine chunk_soundScript C hs160 ?_ 78 0x6d00a436c0520ca1b06d00a436c0520ca1f21b60290da4006a0e21b60290d80062180250c1155023302d7046701b069800f20148012060c1a60290f00a4260db01483285e86c30114087c002d70c36006a12009001a801621800621a60d3060450810d80a40149032200e2c03b3807f3083f0d3000134248901483285086482402908109036029050304c1360290650d30148328a88e2813b81b980094e015ec07358 s160 y0 1472 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s161 : List ℕ := [823, 751, 733, 607, 367, 127, 103, 47, 43, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs161 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d161 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s161 y0 5229 → False := by
  refine chunk_soundScript C hs161 ?_ 78 0x6db014832861b0088340290d201484090360290c13a29a0002230d0204c183030809800d8360db01483285e8025a06a40163805a705ff0c30d836980a419436980a41942845c434c130148408698360290810bd0da0148090360c08a1b04c1b01486c0521b22623fa1b6c0520ca036c1b602901b00350d512d0d80c1e019001b436032180250d80009a04c40111814b821f8295840384f780181e1b0c98302280db06c03c006a1321e200a2810180050603ccc260002688038 s161 y0 5229 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s162 : List ℕ := [23, 5, 7, 11, 13, 19, 31, 61]
private def hs162 : List (List ℕ × List ℕ × ℕ) := [(s158, y0, 1376), (s159, y0, 165023), (s160, y0, 1472), (s161, y0, 5229)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d162 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s162 y0 38 → False := by
  refine chunk_soundScript C hs162 ?_ 78 0x4d00a42069020228409d01304c0520234340d0340290c13a1201486c1834081a060450d80a4444260291dd01306da6029065015a1d21b6d80a419405686983c0290810d8360d80a42043c0d8378336029065003544445a4360db000820fa184c1301486c1b60c08a1021b2001ad00012812581af82af833b80d837805201c404c0340d201486081000019028a06d40fe8003200d2c2c1c30bc06dd88af8 s162 y0 38 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs162, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · cases h; exact d158 C
  · cases h; exact d159 C
  · cases h; exact d160 C
  · cases h; exact d161 C

def s163 : List ℕ := [5, 7, 11, 13, 19, 31, 61]
private def hs163 : List (List ℕ × List ℕ × ℕ) := [(s12, y0, 581), (s14, y0, 327), (s31, y0, 384), (s137, y0, 104), (s154, y0, 44), (s162, y0, 38)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d163 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s163 y0 18 → False := by
  refine chunk_soundScript C hs163 ?_ 78 0x4826405201c41440521814081304045018a2ea130281301484084980a4194140980a42680521b60290650f91a90502602909201486980a41943e434c0521306c05210222a1a20808a1a06810303085c8c8120408181f43408183408183060321b00351291b902bf046707930b1700340818306818368052303480520ca22a183c0290da06c181142743643090206830303086a8026a08d600349301483284c0520414340c1206805218260290f50030a1b60980a40014a1c2000c800320128c0517853d85638 s163 y0 18 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs163, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · cases h; exact d12 C
  · cases h; exact d14 C
  · cases h; exact d31 C
  · cases h; exact d137 C
  · cases h; exact d154 C
  · cases h; exact d162 C

def s164 : List ℕ := [5, 7, 11, 13, 19, 31, 61]
private def hs164 : List (List ℕ × List ℕ × ℕ) := [(s0, y0, 3848), (s8, y0, 44), (s10, y0, 3362), (s11, y0, 128), (s163, y0, 18)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d164 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s164 y0 3 → False := by
  refine chunk_soundScript C hs164 ?_ 78 0x281301484c1b01484086d80a43619b698004107d0b90f51311890d830902060c004a86e8000640308e28209809820088240290c00648240290d34c0520ca1421a60980a420436d301483285080c3c0f36009403680b50f11490d806c064006d0d1029303bb04b705d3001aac03818240360d2602906509001a8828ae803b20258c052b80af30b3f0221600 s164 y0 3 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs164, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · cases h; exact d0 C
  · cases h; exact d8 C
  · cases h; exact d10 C
  · cases h; exact d11 C
  · cases h; exact d163 C


end OMA.FermatSupport46.Support.Cert
