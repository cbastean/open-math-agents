import Checkpoints.Batch06
import Guided

/-! Guided support-search checkpoints 56 through 63. -/

namespace OMA.FermatSupport46.Support.Cert

def s56 : List ℕ := [131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs56 : List (List ℕ × List ℕ × ℕ) := [(s55, y0, 162948)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d56 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s56 y0 132072 → False := by
  refine chunk_soundScript C hs56 ?_ 78 0x1b60290db60290650f006980a4360d80a43603218006216a2ca3f204be1b009036029011a1b60c360db014832801aa23a2ea1b78052003e86d201483287805206004a0594012d822586c18600941b40cd80a4007d03120e66155e0360d802506100344063586d80c86d801a86306c1206c0521020078814503320476059e1b0c30c06403680c1022a05743c01e06980a4360c06403e811d030207c403698 s56 y0 132072 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs56, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d55 C

def s57 : List ℕ := [210943, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs57 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d57 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s57 y0 210944 → False := by
  refine chunk_soundScript C hs57 ?_ 78 0x6d82022860da01483286d8360290810d8360db60290650db01483289a8c68f281698681b060c0c21b040d8260c08a1e01486111185098360290810d0360c08a1b06d80a4360290d80a44545b408ec360d836c0521b01485e88a86c1b01486c1b01486c06415430c1b00d80041016218025169029f035f0d8360290d8360290d80250610c3004a1b0603200448600940c2816386c1b0190c06405486c00208b88293853788218 s57 y0 210944 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s58 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs58 : List (List ℕ × List ℕ × ℕ) := [(s57, y0, 210944)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d58 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s58 y0 182928 → False := by
  refine chunk_soundScript C hs58 ?_ 78 0x132029081601484880a4260290bd088260810184320f02040610b90d301483286d00a4340d8302284e8988cd00a4240d8302284e86d80a43cf00a41942844d40a5c19ac004c1301484c160148408781b01486db01483286c1b60320184301901e2292043605b608961304c0521306da01483285086f00a436c1b01484085e8a8813d86c1b6c0520ca1421b60290d80250610db6029001f4360010409a812d81c983858 s58 y0 182928 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs58, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d57 C

def s59 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs59 : List (List ℕ × List ℕ × ℕ) := [(s58, y0, 182928)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d59 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s59 y0 131072 → False := by
  refine chunk_soundScript C hs59 ?_ 78 0x903602909836c0520ca1b60290db06c012806d0c51011950283034309804c1b4c0520ca1421f21b6980a4194284061b6c0520ca1802502021bc029001f401018195826386980a4260d80a4360db01900c213a1ea34a04761606f00a419436d80a419430d8240181442a43c436c1802507d0d80c8600942a46440e0c36d80a419436d80a41943600943004a1b0098260290026408481f902cb0db06c052004c86009409a828784e58 s59 y0 131072 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs59, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d58 C

def s60 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs60 : List (List ℕ × List ℕ × ℕ) := [(s35, y0, 780288), (s36, y0, 195072), (s37, y0, 524288), (s56, y0, 132072), (s59, y0, 131072)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d60 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s60 y0 108632 → False := by
  refine chunk_soundScript C hs60 ?_ 78 0x22018240d80a436c00d41c4484006c1a40c08a000a5021200c0c0d3c06db60290650a10180c813d0f03004a0224061802500f21b402901826006a1a060d0340808a18306a80db01486c06430d801a83e88081a119b01486c182601b60290d80a436c0521b60290d86004a0fa222306009403c81278006c600f8c02398052308870900009a1b0681a014840801e202d7c062f87678 s60 y0 108632 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs60, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · cases h; exact d35 C
  · cases h; exact d36 C
  · cases h; exact d37 C
  · cases h; exact d56 C
  · cases h; exact d59 C

def s61 : List ℕ := [8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs61 : List (List ℕ × List ℕ × ℕ) := [(s34, y0, 110589), (s60, y0, 108632)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d61 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s61 y0 54801 → False := by
  refine chunk_soundScript C hs61 ?_ 78 0x321b6980a4194284360db6032018427436032180250a91b1020b0d301486c1bc0290650db60290db06d80041011203b44a46f43c009436c0521b019055004040ce81e3826186d80c80610c0640788343861b6c0520ca1802502021bc029001f430190de06c06415400c5021a00e1c06dd8781306c0521b602919b6c0520ca330c260002680a10d8004102ca34204e6057e06c608463361802500f21b00d802500da03740e681058cd86d80a4007d01a221a186026018006901921b00db06c012830801a2046434c052000890048600e7c3600104165c3698360290810bd0044406f98 s61 y0 54801 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs61, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d34 C
  · cases h; exact d60 C

def s62 : List ℕ := [37591, 11743, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs62 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d62 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s62 y0 70458 → False := by
  refine chunk_soundScript C hs62 ?_ 78 0x360db00350d300350711110d3000820fa1200db014807109806de01480c064062810d1710d866d201480710ad0d80a450406c300c86dbc0320aa12219a009086c1b0190550db60290650c36c0521b06c036c1a602906500070812918d1e50d80c800da00c8c0dec36c064006d0c0128109059319b60010404480d10d83004a0224042180a4f0d800410ca30db00c36032018436009436c052003e811903fa009bc0163892d8 s62 y0 70458 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s63 : List ℕ := [5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs63 : List (List ℕ × List ℕ × ℕ) := [(s62, y0, 70458)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d63 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s63 y0 9888 → False := by
  refine chunk_soundScript C hs63 ?_ 78 0x24081b014848801a838869001a80d806d800410112186db01486c186c012806d0b510d1a1007d40125803830089611044101142602901e00350db01486c1b009801a84c8788c28006661a04410203084900a419430480521304c0521021260290980a406484c00d4069801a86f00a406d801a80c360db000820fa0076814103f200a9c2409301486d80a41943e404c1b01900c21b01900c205540177834186db00082022406883e786c1301481806436c0521b06c30114274360db004a01b42a44040600940b0c30c0643019016a0131c08758 s63 y0 9888 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs63, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d62 C

end OMA.FermatSupport46.Support.Cert
