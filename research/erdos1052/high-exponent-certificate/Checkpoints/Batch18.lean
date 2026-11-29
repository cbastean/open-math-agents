import Checkpoints.Batch17
import Guided

/-! Guided support-search checkpoints 144 through 151. -/

namespace OMA.FermatSupport46.Support.Cert

def s144 : List ℕ := [8191, 3301, 2161, 127, 73, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs144 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d144 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s144 y0 8192 → False := by
  refine chunk_soundScript C hs144 ?_ 78 0x26482022840824180481301486d80a419436c064154360de000820fa1aa1300d8360d80a42040728481301486c3360290650bd01e000823d206c60a6e0d160e361304c0521b6980a41942843740481b06045090200c00310983602901b0601b0cc0521b060db0008202243f46b4361b6006a01f400dd0c0640b6803d70095e1200d806800d400b10d8300d836029011a009280277010be0251c05958 s144 y0 8192 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s145 : List ℕ := [127, 73, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs145 : List (List ℕ × List ℕ × ℕ) := [(s143, y0, 7370), (s144, y0, 8192)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d145 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s145 y0 1472 → False := by
  refine chunk_soundScript C hs145 ?_ 78 0x6c09060c1240290650f50980a4160290980a424090306c05213a0404360982060983480520ca1b01488a8d28020b0db01486900a4306900a4240900a420436c0520ca35204b61301480d80c8000224001904630d0306900a430408481824081a01484e860d00481802885a86c1b01486c1a001a600104009510515d0da4c0520ca000c50d8004102fa07760c16003ab8 s145 y0 1472 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs145, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d143 C
  · cases h; exact d144 C

def s146 : List ℕ := [127, 73, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs146 : List (List ℕ × List ℕ × ℕ) := [(s142, y0, 8192), (s145, y0, 1472)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d146 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s146 y0 966 → False := by
  refine chunk_soundScript C hs146 ?_ 78 0x9030480521b01484813014860d80a43d40068a04c0521020240d80a406c130180641f4260300c84c1b06c05210203004a2723ca05d6001e7804e3052f013001b00b001a86db01483286c1b06dbc029065015a00808ac8d880d8360290c1860d80250610dbc029065015a342001438055f00c8601b3c076384c18260c08a0240980a434c002084d80a40090200db014869301483280c06408081a10c36006a004a802f30077608ee0a6e130001342401a40d80a420436db06c0521020324414504002470d861b0600a2029407c878002081b10db014800fa0154c06298 s146 y0 966 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs146, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d142 C
  · cases h; exact d145 C

def s147 : List ℕ := [8191, 6007, 1627, 751, 367, 127, 103, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs147 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d147 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s147 y0 81667 → False := by
  refine chunk_soundScript C hs147 ?_ 78 0x2409014848a01483286d30148328508b884c3260980a42042f4454260930148328cdb01483285084d80a43783011420436c1b60290650bd0d83780521a6029098360290811151a90203033b09836c0520ca1b60db01483285e86d80a436c064154360321b0008218a30a043606a6089e123613079b6c0520ca1421ba2321b60290de06c05210217a1b06d80a4360321860018808510919d0d83600941843c0094360320036879e014800fa03140fe8173828d8355842d89bf8 s147 y0 81667 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s148 : List ℕ := [751, 367, 127, 103, 47, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs148 : List (List ℕ × List ℕ × ℕ) := [(s147, y0, 81667)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d148 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s148 y0 1078 → False := by
  refine chunk_soundScript C hs148 ?_ 78 0x1b4c0520ca1301484c1b40290d0360c08a13a262160148f080db01484c1b01486980009a1121b6029090260290036c052003e815109836d301483285086e8029a06c609b61306009434c0360db01486c01286980009a02540988e280046e00adc0187800094021586c18360c30190610d300350710d006c1802885a811f869001a86c06403086da60290650a101b0008205940a5c360010436c012806d016a01bdc08938 s148 y0 1078 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs148, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d147 C

def s149 : List ℕ := [4194271, 131071, 16381, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs149 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d149 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s149 y0 11805304 → False := by
  refine chunk_soundScript C hs149 ?_ 78 0x22081830c8182602909d0d8304818303086a848182060900a4360290d8260290c12000821860320c233a1b04c0004d0c01286c034c00d4008901f204460ab61a060d8302286c03601800620284414240803060980009a09044052034c00d403e869801a80d802500da2321a6006a0044803470092e0d861a060c183004a1200c1836c0521e0190d806c0004d017a05340f68029709030c0d836029081004a402858 s149 y0 11805304 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s150 : List ℕ := [131071, 18541, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs150 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d150 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s150 y0 134507 → False := by
  refine chunk_soundScript C hs150 ?_ 78 0x4900a4340d80a4240c1b0c0450b91690120601e06d83c0320aa15a1d21b6c05201c43601b60290d836c064006d0a910103421b06d80a419436c0521b0600941f44440600940135825782cd86d801a861b6006a004486c1b06009404480ed03f21b6000268095006d602b3c360db60290650a10d80c86db01480710d836c0520ca03004a04a4081c0a6c003eb01f261b6db01483285086e86d801a86c0360c064360d836009418400d112900784360d80a430d801a83e86c1b00c0128448600944d4002ab00a76017dc03ad8 s150 y0 134507 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s151 : List ℕ := [52321, 26161, 8191, 523, 367, 131, 127, 103, 73, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs151 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d151 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s151 y0 85761 → False := by
  refine chunk_soundScript C hs151 ?_ 78 0xc260f00a420436c1e06c06436c012806d016a2723223d2036032018401678781b061b60010400950dd0d806c1b00db01480710d502721b60010406c1806c064360002680dd0d824003004a12a18025029a00b9c01dd86c1b0604501306c0521b01905501200d301480f001a801da057401558039f09730ae703360c08a0240d80a43602901a6000268095036a009fc07118 s151 y0 85761 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

end OMA.FermatSupport46.Support.Cert
