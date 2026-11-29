import Checkpoints.Batch09
import Guided

/-! Guided support-search checkpoints 80 through 87. -/

namespace OMA.FermatSupport46.Support.Cert

def s80 : List ℕ := [131071, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs80 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d80 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s80 y0 33292034 → False := by
  refine chunk_soundScript C hs80 ?_ 78 0x640c11040810604c8481b01484086c1b0148408481b01484084c052120401b0600a21b6001041f436c002083e86d8004107d02d70880681002886c01283086980090060c01280b1025a18006207540d2c360321a400240183019014a04840b48f6868183048103060c064314360321a6001040095024a1b6c0020808901a212060d0302280db014807101b06c0521b0190c06405486c0020860320087c01ed86c002084198 s80 y0 33292034 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s81 : List ℕ := [243871, 16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs81 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d81 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s81 y0 372872 → False := by
  refine chunk_soundScript C hs81 ?_ 78 0x1a009001a8c03218360320aa18240818360290d020c0c1806d801a801121b060d8360c0641c400e102c200bec260d80a40014a180062186c180250c06406881250f0360d060681b01484087a8a686d80a4194360db01483285e80067e0280c36032180c80a9090060c03c001043004a180c86818360c18600941b438436006a071401c386c00208 s81 y0 372872 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s82 : List ℕ := [16381, 8191, 7621, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs82 : List (List ℕ × List ℕ × ℕ) := [(s81, y0, 372872)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d82 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s82 y0 131072 → False := by
  refine chunk_soundScript C hs82 ?_ 78 0x340818306c1b01486c0521836c0520ca18694340db01486c05217a22a1b06980a43c00941843d436d802500da02d43c409bc36c0521b01486c0643c009418466012040c1b06045003b436d80a4001120344094c30c301900da0304119c3600943603200368109069b0db0190db0190550db003500224524734010b80d0004101121200db602900e21b0cc3004a01e42d401250041e1b019001b401958 s82 y0 131072 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs82, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d81 C

def s83 : List ℕ := [8191, 7621, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs83 : List (List ℕ × List ℕ × ℕ) := [(s80, y0, 33292034), (s82, y0, 131072)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d83 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s83 y0 15242 → False := by
  refine chunk_soundScript C hs83 ?_ 78 0xa040980a424006a136980a4194284074800340c034c00d400890d800410c064360010408cc36090060510db60320aa005487284802400240d80a40099022a0614361b6029001f406881190d800410d802500da0b8e1b4800d41c466d80a4007d0b919b019055002a46004a05861a00d026029013003500424301903821b01900c21b00082039fc2401b0035002c407db8 s83 y0 15242 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs83, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d80 C
  · cases h; exact d82 C

def s84 : List ℕ := [131071, 13183, 8807, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs84 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d84 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s84 y0 404114 → False := by
  refine chunk_soundScript C hs84 ?_ 78 0x2201a040da01486c052183645342601b6c00d403e86c0643182601b60320aa0360010408c818903ba044e1b6001043004a03740f1c30da40290004480d1024a0187c1a4c6619a0148c0810d834c0520ca130780521e06c1bc0290650bd1151c502b30db003507101900d0200510db0035071088300900009a19a0013586c1a0604501100c01743608030190c368052003e80d10d800410042e00e5c057f8 s84 y0 404114 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s85 : List ℕ := [131071, 75181, 37591, 35227, 8807, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs85 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d85 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s85 y0 131072 → False := by
  refine chunk_soundScript C hs85 ?_ 78 0x1206db01483285080d83c0d836db60290650a101d224a2fa3aa1b60290d80c8c33c0d86d80a436009434c05200089024a0714010d8133816780327037f0de079b6c00d41c42b43a44945f40cdb000820fa006886d80041011200e2c1f6c21fc2bac66d80c82a86c1b6c0520ca142336de01483285086e879b09806c00d400b1020a2822fa1b6006a180250c502af0407053f060f0186db0d820090360290c02a40141032a3a2041e0099c06c18360186c002086c012806d02620684011186c1b000820294030586578 s85 y0 131072 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s86 : List ℕ := [8807, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs86 : List (List ℕ × List ℕ × ℕ) := [(s84, y0, 404114), (s85, y0, 131072)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d86 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s86 y0 11573 → False := by
  refine chunk_soundScript C hs86 ?_ 78 0x36980a4194240c034980a460408280260d201483285e8698260290810bd000456064e076e1b6006a32601b06d80a41942f448406c0068036c0020808901f205d4018d81e58241101484c10260c08a1721b6c052003e85c8004d61b60290980a4240db01483286c1a40801442401b60c36d3014807101b060094301901a20714010781338167800666074e08e609b61b60290d800620da2020e0e036c012806d016a03f4049d8 s86 y0 11573 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs86, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d84 C
  · cases h; exact d85 C

def s87 : List ℕ := [131071, 11743, 9397, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs87 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d87 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s87 y0 1322222 → False := by
  refine chunk_soundScript C hs87 ?_ 78 0x1a0680521a060d80a4274340c103048120148609d0d03061806436c00d4360c0643019018a2ca047e078e1b0190d8060320224434340c1b00c1a60d80c82a80c012811902c207b4360d8360290810d80c80610d830190f00009a03e4014f8054b0d030c03203408103060d03060c18305a86c01283086db06900a460408003f40a28c0860320104c027b8 s87 y0 1322222 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

end OMA.FermatSupport46.Support.Cert
