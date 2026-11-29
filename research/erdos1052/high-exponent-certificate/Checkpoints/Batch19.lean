import Checkpoints.Batch18
import Guided

/-! Guided support-search checkpoints 152 through 159. -/

namespace OMA.FermatSupport46.Support.Cert

def s152 : List ℕ := [8191, 523, 367, 131, 127, 103, 73, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs152 : List (List ℕ × List ℕ × ℕ) := [(s149, y0, 11805304), (s150, y0, 134507), (s151, y0, 85761)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d152 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s152 y0 14493 → False := by
  refine chunk_soundScript C hs152 ?_ 78 0x281826c0521301485e809836d80a419428436c0521300f036c012806d0a91011650d806d80a4361b06c0521b6029065024200c08de812986db003501b00c0128095029a0654122c1b0c00190109e1a609301483285e84c0360db01483285e890800321200d800410d826000268603203e40ec804a709036c0521b01485e8481b01486980a436c0520ca1b06c06415436001886c002080e91c502ef03af0db00f36c0020808901a204640c4860320086c30db01480d80009a03e43019032a1e060980009a0334368052000032034405938 s152 y0 14493 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs152, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact d149 C
  · cases h; exact d150 C
  · cases h; exact d151 C

def s153 : List ℕ := [127, 103, 73, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs153 : List (List ℕ × List ℕ × ℕ) := [(s152, y0, 14493)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d153 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s153 y0 128 → False := by
  refine chunk_soundScript C hs153 ?_ 78 0x36098206c05213a1b6c0520ca1421b6c01283084e86c86db01483280172336c06415424434c0004d09b014800224240c1300d801a84c86900a404c3260290650bd0d3014800fa1b60290d3000820fa1a6006a1b602901b0190d80a400c502e2180c812d8007860c16186980a4260de6d801a83885680202052468408dc260db60290650a101a0401b06c0521b01480e50c361b004a18025018204540ae81b10c012803a7009ee01f3c001901f6e0450c092d8 s153 y0 128 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs153, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d152 C

def s154 : List ℕ := [37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs154 : List (List ℕ × List ℕ × ℕ) := [(s146, y0, 966), (s148, y0, 1078), (s153, y0, 128)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d154 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s154 y0 44 → False := by
  refine chunk_soundScript C hs154 ?_ 78 0x481034081818434081a060c181f43c43408183408183060990d03060f001a800e1023b0db402900e2136c0520ca0240c18260900a4304e8481301486c1b6c0520ca1421f23520360582000ba13001b602901b4c0520008901a205f42408183480520ca0086803370006436c05212014801b04c1a601204c05202343c44b430d836c052036900a4360290bd004446c400223027b043f0012fc02ef80a9b01bee1dc61b06c12060450db0148328988000640f488f38 s154 y0 44 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs154, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact d146 C
  · cases h; exact d148 C
  · cases h; exact d153 C

def s155 : List ℕ := [524287, 131071, 26161, 8191, 6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs155 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d155 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s155 y0 615314 → False := by
  refine chunk_soundScript C hs155 ?_ 78 0x360db01483286180c80d30600a200528481806c1b6c00d434c0520360f0025061018a2ca0010f81358600940199803cf00ab61200d801a80da0600a21a0601b06c0521b01480e51650d0300d8306001e4360c18025014a39a0021b86d801a84c1806c1b004a0c21b000c41b4016d1ed000a9c6601b06c0521b004a0c2009486c1b609806c0640308628026a2e218025004560100c06258 s155 y0 615314 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s156 : List ℕ := [6007, 5503, 4831, 751, 151, 127, 103, 47, 43, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs156 : List (List ℕ × List ℕ × ℕ) := [(s155, y0, 615314)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d156 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s156 y0 6008 → False := by
  refine chunk_soundScript C hs156 ?_ 78 0x260c0646098360320aa13001a06c0520360d80a436c0520ca330f001a83e80c509806c002086c002081210d0360c08a0360c1e0001e8085020a07a402bf806570c30c06403680c100fa60232c049786d80a43619b6c0520ca1421ba26a02601b60290da06c05210217a2a21b6c0520ca1b60290d8360db60010404486288e8ba86d80a436032186d801a86c18060094058815d1a50c3c0321b00082034436001046240f8c3600943004a1b0603200448179062f087701b004a1b0603200448125015861a06c1b0148408003204b43004a039cc08498 s156 y0 6008 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs156, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d155 C

def s157 : List ℕ := [6007, 4831, 751, 151, 127, 103, 47, 43, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs157 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d157 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s157 y0 6008 → False := by
  refine chunk_soundScript C hs157 ?_ 78 0x98260290d201486c05217a1206c0521306da602900e215a1d22821b0190db60290d836d80a4038856882803623da04e61b60290d806c1b004a0c213001b00db0148071003b40b48025f02d309800f02c09806d80a436c1b0190550ad0e917d1e1023b01b6c0520ca036c1b00082029436001040ae8024700a7e1300db600104044860018813103420f1e1a60290004485fd886d8 s157 y0 6008 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s158 : List ℕ := [751, 151, 127, 103, 47, 43, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs158 : List (List ℕ × List ℕ × ℕ) := [(s156, y0, 6008), (s157, y0, 6008)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d158 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s158 y0 1376 → False := by
  refine chunk_soundScript C hs158 ?_ 78 0x1360290db06c05210217a1b60290da60290d80a42f43e463436090302286d80a4360290f034c0520ca336029065151023f001b60290903c0290da4029001f42e436f00a41943609036029081018690360290810035436d801a80112034401158035b090360290d836980a419434c1b01484085e8c68f280055e0e4e119e00263c340c0441b04045002601b60290db06c33603201842743d466c180c807d0b90d8360320aa15a0019580383008661bc80520ca036c0521b06c06436001043144740de80056601e8c04518 s158 y0 1376 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs158, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d156 C
  · cases h; exact d157 C

def s159 : List ℕ := [28387, 8191, 1471, 823, 151, 127, 103, 47, 43, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs159 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d159 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s159 y0 165023 → False := by
  refine chunk_soundScript C hs159 ?_ 78 0xd2014860d8360290d8606c1b4006a0e21b4006a0e22d23ba1b602919b014879800410db6029065002e40b88103815582bb86da00350710d836c0520ca1800f103b21b060321b6d80a419400b902021b60290d83c0d83600941842e44445a436d80a419428430190d836032306d300350022406881251a90db0008202243603201840d2c36006a0038d86db014832878052183c0c180c8468600081c05a58 s159 y0 165023 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

end OMA.FermatSupport46.Support.Cert
