import Checkpoints.Batch10
import Guided

/-! Guided support-search checkpoints 88 through 95. -/

namespace OMA.FermatSupport46.Support.Cert

def s88 : List ℕ := [11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs88 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d88 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s88 y0 225528 → False := by
  refine chunk_soundScript C hs88 ?_ 78 0x360d80a4306da01483286c1a06c101142743d436c0521b6c0520ca14226a1b06d80a419436db00350710ad0e91d50f0340d2014860810d9131068f01e0190d80a430c01283686800d4360c1a060c0c21b060c36006a1b0008203e45b43c0010430c012807919b6032003680b50c003102ba0a2e120401b0600a2180250d80c80610db004a01b4301901fa1a0681811436c00d41c436c00d41c46c0f00c8603202a43004a0584360db003507100384024583d587758 s88 y0 225528 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s89 : List ℕ := [11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs89 : List (List ℕ × List ℕ × ℕ) := [(s88, y0, 225528)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d89 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s89 y0 131072 → False := by
  refine chunk_soundScript C hs89 ?_ 78 0x1e06d80a41942401b00350d830d800410890d806032004a8d28600940b0c0680301900254024d86f00a436c06415424436d80041011218a1b6c012806d016a03f4318064360d830228016a1b06c12003508d0d300350710d8360d80a4204360290d80a430d836029002643004a18603201b40ee803a300ae61200d8300510033403ff80b8f0d0060094360db01483286c0521b6006a1e004a01b4301902c200acc01c38 s89 y0 131072 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs89, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d88 C

def s90 : List ℕ := [262111, 131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs90 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d90 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s90 y0 316392 → False := by
  refine chunk_soundScript C hs90 ?_ 78 0x360818240d00a4360d8060510a90d80c82a878064154098c34800d43060d06060d0340290c1a040d8202286c0522221837805201c40a6c360d200350d80a432406c1b6006a0e2035436018025012a00c0c360db01905509101802502aa1b00db014807119b01486d80a419406c1b60002684486c0004d02d2053e001e58603867786c186d80a403886c03004a02545f43c001886c1861802500f21821b06f00a419406c012806d0d8306c06436c0521b06c002084c8028a180062008dc3004a00c6c02658600940341839784a18 s90 y0 316392 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s91 : List ℕ := [131071, 13183, 9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs91 : List (List ℕ × List ℕ × ℕ) := [(s90, y0, 316392)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d91 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s91 y0 196584 → False := by
  refine chunk_soundScript C hs91 ?_ 78 0x90306db014832860c1b21b6d80a419428437436c1206c0521021b21b60d830db004a0c202a43c45246847740c8c04803601b07806415405c8680061b6029098360290810d83600941842e406c18005d0054600c1c01c9804fb0c36c05201c400d10c003100db60e4e1b680521b060c36c05201c4360320aa27a362048e1bc009430c360d8006201e406e8131030a0088c09bc30c002682dd8 s91 y0 196584 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs91, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d90 C

def s92 : List ℕ := [131071, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs92 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d92 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s92 y0 413490 → False := by
  refine chunk_soundScript C hs92 ?_ 78 0x66c0521b06d802506109d0d80c86c0643601300013405e814d0d802500da009ec0ebc360d80cdb004a0c213a00788aa86c1b01486c06430c260010404a86e8b086180c861b6001040448688681204045090306c181142e4260d80a434c00d42601b004a01b43445c4088c003ff059f0c3004a1200d801a86980a406c1b014808d12d0d836d80a41942840600940b2803970d830d801a83e84c006009405081b1062300399c082f8 s92 y0 413490 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s93 : List ℕ := [150343, 33023, 18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs93 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d93 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s93 y0 294427 → False := by
  refine chunk_soundScript C hs93 ?_ 78 0x360d80a436d80a419436c0521b619b014832801aa1b6029001f40e4812f819f86c06436c1b6006a0e21b0190d802500da03f401018025b0d806c064619201480710b9090360290d201483280d834c002083e86180c806d02fa1b06c00208c001881050081e1b061200d800410c06407c814d036201ddc03fb86c03480521306c0521020360002681a9004361b480521b014809800d0260290026408a86c0004d0052e1b0008200d7c08918 s93 y0 294427 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s94 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs94 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d94 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s94 y0 53148 → False := by
  refine chunk_soundScript C hs94 ?_ 78 0xd2240520ca182f434880a419430650260290813a0a040983441011420434c0520ca2da3c21200d801a84c81d9825784c1a60808a1b602906511516d0da40290650db0148481301484c1b6c0520ca1421306db01483285087c8111817181c3823384c12480520ca1a60980a42042f463436980a419434c1b01484085e84db01483280da4029090360290811150d201480d8360290d836db014807100314404564082c0aec112c36c1b06d80c82a8488748a080d806d8004101121b004a01b40ca81a78461854786598 s94 y0 53148 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s95 : List ℕ := [18793, 9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs95 : List (List ℕ × List ℕ × ℕ) := [(s94, y0, 53148)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d95 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s95 y0 33024 → False := by
  refine chunk_soundScript C hs95 ?_ 78 0x781a60980a42042601e06db004a0c213a1b226232a05061a60980a42042601e06db00082022431447460436db01483286c1b06d80c82a8488748a0810980db01486db003500224360010436c186009403c80dd024a00a5c36c002086d8004101120504025b86c1b06c036030025012a04145743600104011984e7863d80faf09034c0521a60290650f90db6c0520ca1421b6d80a419428437430db01486c1b004a0c217229a1a602901b004a01b443430c06430190a903ab05d30db480520ca1421b6d80a419428437430d83601b004a01b406e81410d800410c0128025b0d806d300d802500da0374092816d03ba01a6c07238 s95 y0 33024 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs95, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d94 C

end OMA.FermatSupport46.Support.Cert
