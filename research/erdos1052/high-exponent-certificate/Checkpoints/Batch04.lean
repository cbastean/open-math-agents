import Checkpoints.Batch03
import Guided

/-! Guided support-search checkpoints 32 through 39. -/

namespace OMA.FermatSupport46.Support.Cert

def s32 : List ℕ := [3181, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs32 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d32 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s32 y0 129683 → False := by
  refine chunk_soundScript C hs32 ?_ 78 0x360980a4204813014840d2014860810d301484c1b01484088a86900a41940c9c36c0521b60290d80250610d826003019012a1b000822ba0506064e1b06c0521b0190550c1b00db0008202243004a1b060180c8603203b4013586d8004101120123c2601300013405e86032120680521b4006a0e23360290650c1206c0521b01486c86c1b6032003680b510d0d8078002085286d80250610c06439430190c064034d8 s32 y0 129683 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s33 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs33 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d33 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s33 y0 196584 → False := by
  refine chunk_soundScript C hs33 ?_ 78 0xd036c0521b06d80a41942f430b680f0306c1b0148783078360010436003004a02840b281ad1f5024f0d8025061039f098360290c3600d836d801a80112186c0020860301900f204f4011f802b30d03060321b019055004a4360c3004a0da006e86c18600941b400dd00d460efe17be1b06c1b60290650bd09836f00a41942843e430781b6c0520ca1421b6c1b0190550ad0e90c0128bc86c1b0148cc1b0190d8060320fa180251550d8360290026409dc3c009403686c1830090306c052005a815d055f0d86009403c86009436001040c286c01286c002080dd0aff01200013407158 s33 y0 196584 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s34 : List ℕ := [108631, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs34 : List (List ℕ × List ℕ × ℕ) := [(s33, y0, 196584)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d34 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s34 y0 110589 → False := by
  refine chunk_soundScript C hs34 ?_ 78 0x1200dbc02906519b01480db6029001f4360321b00d8360320aa02e40603205f401078031303c304a30014bc26d0004109006180c806d0d80c8698360290005280ed02fa04fe06760360d300013404a80f90098e33004a01b436d80041011203443409020228098360290d80c84800680004d01921b0781811436c0520ca00a4802d30073e1a0609801a861b000821121b4029181b00350d836c0520ca006a8cd80250610c0640788681b0148798004107d0d80c82a86c002086c002086c18000d200cdc0345808370d836029002643600104071f8 s34 y0 110589 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs34, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d33 C

def s35 : List ℕ := [131071, 121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs35 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d35 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s35 y0 780288 → False := by
  refine chunk_soundScript C hs35 ?_ 78 0xdb61808a1021b40290c1a04818114360290f50d8360c08a1b004a0c21b060c6004a300250c10d830001a436c052003e813d86c03000c436c0020878003100f21200d801a869801a838869801a838869801a84c036006a1322720260d80a436009418430c06436001043600940368b684c1b06d80a41942f4012d0082e01ebc048f809ff0e2310070c36001886c1204c052102000fd034a12000134013b8 s35 y0 780288 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s36 : List ℕ := [121951, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs36 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d36 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s36 y0 195072 → False := by
  refine chunk_soundScript C hs36 ?_ 78 0x6db60290650c17a1b06db01483286db01483286db004a01b42a43946d40a1c0bbc36081306c0521b06c0521021853464c0521836d8302284086c036018360c1b0190c0642743004a2ca3ca04961b0c3c0300062028407a81490c01281e50d802500da0bee0d6e1b06c0641543401b00c00348600943601b60320aa00548119004ee1b0190d802500da03f4123c360c36c1b6c0520ca1421f21e004a1b01900c203f401378 s36 y0 195072 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s37 : List ℕ := [524287, 132071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs37 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d37 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s37 y0 524288 → False := by
  refine chunk_soundScript C hs37 ?_ 78 0x19a01486c0520360db01483280da00350d00480306002143a43601a402900e2180c8026a00bec020786c0300d006c180600f21b0601806d801a86c1b01480d300350d80c82a81011bd0d80c86c052006286d80c82a86c06430db014800fa03445540022f0db01905501b01900c204e4039983f586c18005d0133e0291c360db01486c05217a1b019055006c40 s37 y0 524288 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s38 : List ℕ := [195071, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs38 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d38 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s38 y0 262112 → False := by
  refine chunk_soundScript C hs38 ?_ 78 0x481b01484403068030288481a01486c0521b04098360291813a1b00f006c036032180062030430db01486c0521b06d80a41942f434c0521b06c0521021b04c00cd80a4007d01f22a21b0600943004a1a2072e03004a017ac0327807bf0107e11661406163618561b0cdb01900c213a1b21a402901b602919b004a0c213a0360d80250610d80c86d80a4360d83004a0fa1aa2d2001038030b009261b6c052003e86c01286009406081b50d80c86c0360c3601b061802506d0037436018025012a0084c013b802eb035f00102c05bd86758 s38 y0 262112 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s39 : List ℕ := [196583, 131071, 8191, 5503, 367, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs39 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d39 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s39 y0 407222 → False := by
  refine chunk_soundScript C hs39 ?_ 78 0x48180440240900a420426d80a41942843401b06c1b60290650bd1150c36c0521b06d80c82a84886d80a436c00d436c002086d301483286d80a4260980a4360d80a42044c436098260290810db01486c0521b06d801a8388cd80c82a8488c4813b81c782c984c1b01486d80a4360c30d802500da03044245847d43600946004a18603201b40ae8043f015f602f0c063f86918725877787a3887f89798 s39 y0 407222 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

end OMA.FermatSupport46.Support.Cert
