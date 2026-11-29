import Checkpoints.Batch15
import Guided

/-! Guided support-search checkpoints 128 through 135. -/

namespace OMA.FermatSupport46.Support.Cert

def s128 : List ℕ := [4194271, 524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs128 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d128 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s128 y0 5011928 → False := by
  refine chunk_soundScript C hs128 ?_ 78 0x6900a4360d201486980a41943e4544240d80a436c0521b06d80a41942f4544080c34c0521b06c1b01484086c86c1b602906519e0148781b06d801a83886489086d80a4360c36c00d400890d11290d830db00013404a86e861b60db0035071003840948600947140cac149c1c6c205c270c34c0521b06c05210222a1b0681301484086c1b06c0521021b23c21e6d80a419428436c0521e06c1b004a0c21721b0600943004a1a20426056e1b003519a6006a0e2006282958 s128 y0 5011928 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s129 : List ℕ := [524287, 262111, 131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs129 : List (List ℕ × List ℕ × ℕ) := [(s128, y0, 5011928)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d129 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s129 y0 1460168 → False := by
  refine chunk_soundScript C hs129 ?_ 78 0xda402906509301483286d20148328690260290810bd18d0d301483286c0521b060c0c21bc0290c0642b404c1b01486c1b0148cf00c82a86c1b004a01b431461408dc360d83603201842e408e8221824780d836c0521b60290650f90d83680521b0680302885489e86d006180c84c0004d01d205646543004a075e186c00d4360d80600942243609800d8360c08a005a8928032a054e1b0008200f7c04b38 s129 y0 1460168 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs129, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d128 C

def s130 : List ℕ := [131071, 8191, 4933, 2467, 1471, 617, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs130 : List (List ℕ × List ℕ × ℕ) := [(s129, y0, 1460168)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d130 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s130 y0 155410 → False := by
  refine chunk_soundScript C hs130 ?_ 78 0x6d00a43480520ca1a04818114360c1b6006a1b01486d801a8388b48ee86c1b01486c064360320aa1b402901b06f00a437805201c44140b486db6029065015a0360094036819d03d704ef05af08970de0190c30f03cdb01483285086e8141032a1b0da600104009501ba04c436c052003e80227044304d705230d8300d201480db6c0520ca02b40101035a024018260c03c00104066815903421204c05218304c18303086c0521b06db60290650a10dd181b01486de0cd80c82a848874892860c0128e8878180c838822580d806d801a86c1b0190550d82401300350990042479424000268030f0071e1200903000ba0334058586db60010404480d10db014800fa071408a38 s130 y0 155410 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs130, List.mem_cons, List.not_mem_nil, or_false] at h
  cases h; exact d129 C

def s131 : List ℕ := [8191, 6361, 3181, 1471, 617, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs131 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d131 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s131 y0 9872 → False := by
  refine chunk_soundScript C hs131 ?_ 78 0x1b06186d83c00941842e4010d0da402901a061980a43401b06c0521021ca1b6006a0e21b0780521b06c0521021b06c06415436032180250a9185098360290d8025061004a4360d802500da180250c01286980a400112008cc360d8004109806c1a602906501306c0521b06d80a41942f40bc8027f000c2c36c1a602906500354012900a8e030fc076d80f9701fde0463c08f98 s131 y0 9872 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s132 : List ℕ := [617, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs132 : List (List ℕ × List ℕ × ℕ) := [(s130, y0, 155410), (s131, y0, 9872)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d132 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s132 y0 1403 → False := by
  refine chunk_soundScript C hs132 ?_ 78 0x1306098260290d301486980a41943e434c0521306db01483285087c8c681b386d80a4260d836c0520ca17a22a1b6c0520ca1b602901800620da2023a21b069001a869800410980009a1f2332186009436980a419405803cf00c82a848861b00c01280950dd1d90db01905501b019001b40a2803bf0096e015bc240026001042480521836c0521206c1b01484086c84c13014840810f8003200ccc02178450004100254066d88618 s132 y0 1403 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs132, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d130 C
  · cases h; exact d131 C

def s133 : List ℕ := [65983, 37591, 8191, 1471, 1031, 823, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs133 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d133 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s133 y0 65984 → False := by
  refine chunk_soundScript C hs133 ?_ 78 0x36c0521b6c0520ca036c186d80a403885c88886c030d801a8cc0360db01486c064360010431456466d80c800da02d43c4002eb035f01b00c360c01443600188079029a06f4030f8349840f84858cdb6d00a4194284374378052186d80a4007d0c515902a30da014801b06c0523006c00310d836029002640a0802270d836c012806d016a180250db60010404480d1004de0166c04698 s133 y0 65984 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s134 : List ℕ := [1523, 1471, 823, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs134 : List (List ℕ × List ℕ × ℕ) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d134 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s134 y0 2029 → False := by
  refine chunk_soundScript C hs134 ?_ 78 0x260db01483286d80a436900a424098602284e86c1a60290d301483287c84c1301486d80a436c1b01484085e86d80a436c1b00db60db01483285e8105005646f4085c098c0c1c125c155c1b9c04c036c0521b004a0c21ea336001886001880d902421b0008200c9c05e980c2b0ccf0d86980a42601b60290db0190da00350366d80a419428406c06436009418436c003100f2030436980a4001121b06c01283086009408c8021b00876015bc031b806d7072307c7083b0023dc04ad86c0020869801a878036c00d4008901f2069405fb8 s134 y0 2029 (by decide) (by decide +kernel)
  exact fun _ _ _ h => absurd h List.not_mem_nil

def s135 : List ℕ := [823, 127, 103, 43, 37, 23, 5, 7, 11, 13, 19, 31, 61]
private def hs135 : List (List ℕ × List ℕ × ℕ) := [(s133, y0, 65984), (s134, y0, 2029)]
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem d135 {m : ℕ} {P : Finset ℕ} (C : Ctx P m) : St P s135 y0 888 → False := by
  refine chunk_soundScript C hs135 ?_ 78 0x4900a42040d00a4360290c1b0581a60290650bd02421a06c05213060d201483286c84c1301484084c0521a60290d836c0520ca17a1ac0290651e50d3014807100064163c3609201483286c1b60290650bd036a13001200186c1b6c1a401814423439401391750db014800fa00a1c017586980a4260f00a42042609301484c036d80a419436900a4606c1b6c0520ca1b6f00a41942843746b4360db6c0520ca14230c1b0008202543747a4090c121c151c164c19cc1b9c1e2c004078012f6034bc06dd8 s135 y0 888 (by decide) (by decide +kernel)
  intro X Y N h
  simp only [hs135, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h
  · cases h; exact d133 C
  · cases h; exact d134 C

end OMA.FermatSupport46.Support.Cert
