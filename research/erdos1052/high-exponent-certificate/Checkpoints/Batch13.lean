import Checkpoints.Batch12
import Guided

/-! Guided support-search checkpoints 104 through 111. -/

namespace OMA.FermatSupport46.Support.Cert

def s104 : List ℕ := [131071, 75181, 37591, 16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs104 : List (List ℕ × List ℕ × ℕ) := [(s103, y0, 528384)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d104 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s104 y0 160766 → False := by
  refine chunk_soundScript C hs104 ?_ 78 0x1b06c0521b0148601206c0520360d83c0db00d836c002083e86d800410d800410ed00082c0145816b819f81d38041b04e705330c30190d8360de01483285e80db00350c36c064006d016a042430d836090340290810d80a406c064240900a40014a18025031200c0c01bb861b003500254024f806930d300013404a808c309630da01486c1b60c08a1e01486c89886d201480710d806db003500fa02600026814d0da0680523204c1811427424081306045098306c181142e468400068630006200fec02fb806ef0d830db014807101b00c0128095189007e405938 s104 y0 160766 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs104, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d103 C

def s105 : List ℕ := [16381, 11743, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs105 : List (List ℕ × List ℕ × ℕ) := [(s104, y0, 160766)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d105 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s105 y0 33024 → False := by
  refine chunk_soundScript C hs105 ?_ 78 0x88106900a4204081721826805218204360290980a4260290db01484c05217a1304c0521021300350d836029011a1a4006a01f436c05201c434805213060da014860810f50db000820fa1a04090240290813a1a40290650d0206c18303086c05225a000c86d306900a41942f43e4014d04c7092014809801a86c1b60320aa1b619bc0290650a10044436c06415400a90046606060360db06d801a8388003b44a4019900a96019ac34c00d434c03c006a132007681990d806d802500da02d436c06415400a903fa180c890f8 s105 y0 33024 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs105, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d104 C

def s106 : List ℕ := [11743, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs106 : List (List ℕ × List ℕ × ℕ) := [(s105, y0, 33024)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d106 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s106 y0 13184 → False := by
  refine chunk_soundScript C hs106 ?_ 78 0x190404102040c18306d80a4260290980a4260290d80a471436980a41942843781304c0521021b222a12060c120618301f434c00d41c430f001a83e812d80db0190550d3000820fa00aa86980041098004101f213060c1806c18360c181843c0290db01483286d80a4194013186c012806d0db060003480b10c01280507010161300d601484c03680521b40290650f909806980a436c0520ca1f22ba05d600e6c06de01486db0190550910cd16101b06900a4300d8360290d80062180c85a86c06403080203005b61a00d8360290c06406a81450098601adc058d8 s106 y0 13184 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs106, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d105 C

def s107 : List ℕ := [524287, 131071, 52321, 26161, 16381, 14207, 8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs107 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d107 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s107 y0 607098 → False := by
  refine chunk_soundScript C hs107 ?_ 78 0x360de01483286d80a436032180d80250c01280c1115199022f0db0190550d80c86c1b06d80a41942f400c360c3004a0da186009466030025012a2621b0008213000134018f86c1b001b004a01b4374260036032018436000268a680059601a2c0401844b860360186d3014800fa00688125032a07d4360db003507100384065386c064360903602908101b60290d8360320aa1b06c30db003500fa0344013116d1c502a3006a608ee030db6029001f4062863060094360002680f5029200a4c03f98 s107 y0 607098 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s108 : List ℕ := [8191, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs108 : List (List ℕ × List ℕ × ℕ) := [(s107, y0, 607098)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d108 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s108 y0 11744 → False := by
  refine chunk_soundScript C hs108 ?_ 78 0x882040c120148480521a060450c82040818206810303086c0521a60290650883048102402909d0980a42401b0035099023304a30db60290650d200350130098079b01483286c360010404a86880372008ac260980a406900a4260d80a420400190c3c006a330d836009418400d1024a05b40113803cf0094e01e3c212c24ac220818206c0521a602906500904405210260c08a183602919b014807109801a849001a8481804d00a4306c0521b014813d1bd0d82600360d80a406c036032180c80a90c26002601b6006a01f400f902ea120013000134064802c300836013cc02bf82f3844186c1b01480f000410fd019061200db4029065015a009487c78 s108 y0 11744 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs108, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d107 C

def s109 : List ℕ := [367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs109 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d109 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s109 y0 8192 → False := by
  refine chunk_soundScript C hs109 ?_ 78 0x340c1b01484410204088202284c05212040c1201480c0644340a1c34800d41c43681011434803028846864102060903060c180c84c00d42609301483280c90223090306013000821a001b060017406c81f104ff0d80c84c002086283b784c18240980a404684c130098248052026006a1aa12402901300350f0360db01483286c1b6001041f436c00208c00943447540b0c06c240d80a4046801da1b000820694028b8315800f5e020bc2600104048985298 s109 y0 8192 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s110 : List ℕ := [367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs110 : List (List ℕ × List ℕ × ℕ) := [(s79, y0, 504992), (s83, y0, 15242), (s86, y0, 11573), (s87, y0, 1322222), (s89, y0, 131072), (s91, y0, 196584), (s96, y0, 13184), (s98, y0, 10120), (s99, y0, 115431), (s102, y0, 33024), (s106, y0, 13184), (s108, y0, 11744), (s109, y0, 8192)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d110 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s110 y0 7104 → False := by
  refine chunk_soundScript C hs110 ?_ 78 0xc806109d0006404c102402909a0148690302284086980a419434c0521304c05210222a05de1b04c1301484c1b0148408988c484c00d406d866900a4194360290f91510db06d80c82a84880c0128155191000d9c0ecc36c0521200d801a80162054405b180006403080c4b0006437cc36800d424081804d00a4240290980a4260290d80c800da180c3600344052036001040768169037a0087c0239828f86c06404c006c1a40d80a404686d801a8011230200f88026f00636006c0240180250c01280e902b21b06180031016200a0c016d861f8 s110 y0 7104 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs110, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h
  · cases h; exact d79 C
  · cases h; exact d83 C
  · cases h; exact d86 C
  · cases h; exact d87 C
  · cases h; exact d89 C
  · cases h; exact d91 C
  · cases h; exact d96 C
  · cases h; exact d98 C
  · cases h; exact d99 C
  · cases h; exact d102 C
  · cases h; exact d106 C
  · cases h; exact d108 C
  · cases h; exact d109 C

def s111 : List ℕ := [367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs111 : List (List ℕ × List ℕ × ℕ) := [(s64, y0, 7126), (s71, y0, 26898), (s72, y0, 82333), (s75, y0, 9398), (s78, y0, 16899), (s110, y0, 7104)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d111 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s111 y0 4128 → False := by
  refine chunk_soundScript C hs111 ?_ 78 0x1a4c0520ca1b602900e21b4c00d41c436980a403886c03c00104360d830d80c8061016a1b019001b40da8021b0061607ee1a60010426003609830090060d0200c0da186c00d41f40d286db014800fa0068819380074e084e0027d850d8003217c6030000c8079000642440521104090204c1811434c0520ca29a38200137803b700064260130240260c01442d404c0061b000821e00d801a80a502d20794019d848036900a419436f00041011218a00d68cdb0008202243019023200d9c03af8 s111 y0 4128 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs111, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h
  · cases h; exact d64 C
  · cases h; exact d71 C
  · cases h; exact d72 C
  · cases h; exact d75 C
  · cases h; exact d78 C
  · cases h; exact d110 C

end OMA.FermatSupport46.Support.Cert
