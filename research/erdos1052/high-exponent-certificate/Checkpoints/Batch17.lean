import Checkpoints.Batch16
import Guided

/-! Guided support-search checkpoints 136 through 143. -/

namespace OMA.FermatSupport46.Support.Cert

def s136 : List ℕ := [127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs136 : List (List ℕ × List ℕ × ℕ) := [(s135, y0, 888)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d136 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s136 y0 618 → False := by
  refine chunk_soundScript C hs136 ?_ 78 0x90202400d424080a0600a218a1200350d80c82a86de01480710ad01304c0521b60290db60002680950d1165012060b0604c00d42a40481834c0521b01486c1b4006a0e21b6001041f45d4360dbc029000448628480004d199042b0d200350022402b9806e7012a6133e1200903602909026c0520ca17a05e43480521b60290650da60d80a436130780521021921300db014879e004a0c213a1b22da1b061b60320aa027466d800410112034479430db014800fa034401a58056706ab076b0d300082130008203e4047586980a400112027ec059f86ad8 s136 y0 618 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs136, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d135 C

def s137 : List ℕ := [103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs137 : List (List ℕ × List ℕ × ℕ) := [(s32, y0, 129683), (s111, y0, 4128), (s127, y0, 2296), (s132, y0, 1403), (s136, y0, 618)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d137 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s137 y0 104 → False := by
  refine chunk_soundScript C hs137 ?_ 78 0x1a060da40290650c1b01484c1a4900a41942843744d409ec36d80a41942842601a4006a1b00db0148690060320360c1806009406681911cd0db6c1b0180641f4354012902e206e4022b826582bd82f786c12009834c0520ca1306d836c0520ca17a1f22a20012b84c1301486db0d300082004a80e91251610d300082022401318032f00c8601adc00009426c0521601480db01484c186c012800f21a600104009503223d21300013401838041b000640240806980a419464c052036c00d43c01b60290d8004101c228a07c40a4c3481201480d830c180d405a8b88cc002086180c86900a406001880dd02f200f4c03e980032021cc06df8 s137 y0 104 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs137, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h
  · cases h; exact d32 C
  · cases h; exact d111 C
  · cases h; exact d127 C
  · cases h; exact d132 C
  · cases h; exact d136 C

def s138 : List ℕ := [131071, 9343, 9151, 8191, 1471, 127, 73, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs138 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d138 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s138 y0 131072 → False := by
  refine chunk_soundScript C hs138 ?_ 78 0x6da40290650db01483289a80d8360902402908109006c00d4264684360300c8cc1b01486c10360c08a1b06c0521021b06c052186c0020809514502df090360290db6c0520ca02b43a40cf00a40681201480db01480710d8360290d80a4260d80a4260d80a42044c406c1b01486c06436009418439401ad04230d836c0520ca1b06c01283085c80c0128021300fd60229c054b8739879788b38 s138 y0 131072 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s139 : List ℕ := [131071, 18541, 16381, 9151, 8191, 1471, 127, 73, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs139 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d139 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s139 y0 512522 → False := by
  refine chunk_soundScript C hs139 ?_ 78 0x26081a04c18114260290f501b61b01483880b909006d80a419406d834c00d41c400e10252008ec01bd8681a014860d020480521b060c0c21b06c0521023ba0240c1826006a1b0190d30148601b60320aa1b60094184274017502330c30db000820224360002681591a1049709006c00d40603203e4036786900a4241980a42040780240d80a4009902121b60290db6009418427436406032073436c05203019018a0155c07b18 s139 y0 512522 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s140 : List ℕ := [262111, 131071, 18541, 18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs140 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d140 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s140 y0 262112 → False := by
  refine chunk_soundScript C hs140 ?_ 78 0x1b061b06c1b01484080e50db60320aa12203c0186d80009a1b60290d86d80a4360c01283e86c180250db6029065002e4594002bf0064606de00215804ff0c60186c0360db01483286c186c064006d0b50d80062300250c11fd000c0c01c1803e7008ae012ec052d80adb0bf30d5f0c36d80a419405686c06436d80a419406f00a40388a686f00a4061b00d836c0520ca032401450c34c0520360d866c01283084e87a815900084c013b8044f0c3601b60010404480f9029a1b004a1a6000268095026201f9c0501859b8 s140 y0 262112 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s141 : List ℕ := [18301, 9151, 8191, 1471, 127, 73, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs141 : List (List ℕ × List ℕ × ℕ) := [(s140, y0, 262112)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d141 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s141 y0 18302 → False := by
  refine chunk_soundScript C hs141 ?_ 78 0x6c0036980a419436c052036c1bc006a0e21921b06d80a406c06436c012806d016a051436d80c82a84886c1802507d0064401d9820d82af8307879b60290650a10003480521b06c0521020360321b6c0520ca030d80041012a2e21b6c012806d016a03f430d8601b60290d83c009418436c18025011203446e400267005ae00d2c01d78071b090360290d8360010426401610142e16b60094f8 s141 y0 18302 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs141, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d140 C

def s142 : List ℕ := [8191, 1471, 127, 73, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs142 : List (List ℕ × List ℕ × ℕ) := [(s138, y0, 131072), (s139, y0, 512522), (s141, y0, 18302)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d142 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s142 y0 8192 → False := by
  refine chunk_soundScript C hs142 ?_ 78 0x6810340290d0206098302286a8480220c01442d4260d80a430d801a86130008202545047c4220c1806900a430c032300c811d0c36c0521e00d8cd80a4007d01a21802502da0774013f802e304db0d8006c004c000032025436c05202401800621b60d8240c08a13a1ea0661b00082025406e86c1b06c052004c80fd007060118c340c0360002686c18340d80a43680004d0891390d860c01283686001886c1a00180250950c003102b200aec0259805cb0d0204810303086d80a419436006a00f280d3b0e7f0c012869026029081000078883b8 s142 y0 8192 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs142, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · cases h; exact d138 C
  · cases h; exact d139 C
  · cases h; exact d141 C

def s143 : List ℕ := [2287, 2161, 127, 73, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs143 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d143 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s143 y0 7370 → False := by
  refine chunk_soundScript C hs143 ?_ 78 0x1b04c1b6d80a419400b902020594248052036c0521206c05210222a1b0cdb60290650a10dd01b0190db6029001f40628603206740c3c360db60320aa1221b6006a1b009836029011a1b0190db014800fa043408bc0b7c0fac061b06d80a4007d01c21e06d801a86c0360c01280890ed18d0d83004a02242400026803270db6006a0e21b00082120001340d28066f0162e12000134086f8 s143 y0 7370 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

end OMA.FermatSupport46.Support.Cert
