import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-! A finite menu of parallel-triple displacements can be realized simultaneously
by a single four-progression-free set. The separated-block construction
generalizes the six-shift digit construction of @cbastean. -/

namespace Erdos142ShiftFamily
open Finset

def starts (S : Finset ℕ) (d s : ℕ) : Finset ℕ :=
  S.filter (fun x => x+s∈S ∧ x+2*s∈S ∧ x+d∈S ∧ x+d+s∈S ∧ x+d+2*s∈S)

def Free (S : Finset ℕ) : Prop :=
  ∀ x t : ℕ, 0<t → x∈S → x+t∈S → x+2*t∈S → x+3*t∈S → False

def shift (p : ℕ) (S : Finset ℕ) := S.image (fun x => p+x)

private theorem shift_free (p : ℕ) {S : Finset ℕ} (hs : Free S) : Free (shift p S) := by
  intro x t ht h₀ h₁ h₂ h₃
  obtain ⟨a,ha,e₀⟩ := mem_image.mp h₀
  obtain ⟨b,hb,e₁⟩ := mem_image.mp h₁
  obtain ⟨c,hc,e₂⟩ := mem_image.mp h₂
  obtain ⟨d,hd,e₃⟩ := mem_image.mp h₃
  exact hs a t ht ha (by convert hb using 1; omega)
    (by convert hc using 1; omega) (by convert hd using 1; omega)

/-- Two blocks whose separating gap exceeds each width can be joined. -/
private theorem join_free {S T : Finset ℕ} {u v p : ℕ} (hs : Free S) (ht : Free T)
    (hS : ∀ x ∈ S, x ≤ u) (hT : ∀ x ∈ T, x ≤ v)
    (hgap₁ : 2*u < p) (hgap₂ : u+v < p) : Free (S ∪ shift p T) := by
  intro x t htpos h₀ h₁ h₂ h₃
  have bounds {y : ℕ} (hy : y ∈ shift p T) : p≤y ∧ y≤p+v := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have := hT _ hz
    omega
  have either {y : ℕ} (hy : y ∈ S ∪ shift p T) : y≤u ∨ (p≤y ∧ y≤p+v) :=
    (mem_union.mp hy).imp (hS _) bounds
  have b₀ := either h₀
  have b₁ := either h₁
  have b₂ := either h₂
  have b₃ := either h₃
  have dich : x+3*t≤u ∨ p≤x := by omega
  rcases dich with lower | upper
  · have low {y : ℕ} (hy : y ∈ S ∪ shift p T) (he : y≤u) : y∈S :=
      (mem_union.mp hy).resolve_right (fun hh => by have := (bounds hh).1; omega)
    exact hs _ _ htpos (low h₀ (by omega)) (low h₁ (by omega))
      (low h₂ (by omega)) (low h₃ lower)
  · have high {y : ℕ} (hy : y ∈ S ∪ shift p T) (he : p≤y) : y∈shift p T :=
      (mem_union.mp hy).resolve_left (fun hh => by have := hS _ hh; omega)
    exact shift_free p ht _ _ htpos (high h₀ upper) (high h₁ (by omega))
      (high h₂ (by omega)) (high h₃ (by omega))

private def motif (d s : ℕ) : Finset ℕ := {0,s,2*s,d,d+s,d+2*s}

private theorem motif_start (d s : ℕ) : 0 ∈ starts (motif d s) d s := by
  simp [starts,motif]

private theorem small_motif {d s : ℕ}
    (hc : ∀ a ∈ motif d s, ∀ b ∈ motif d s, a<b →
      ¬(2*b-a∈motif d s ∧ 3*b-2*a∈motif d s)) : Free (motif d s) := by
  intro x t ht h₀ h₁ h₂ h₃
  exact hc _ h₀ _ h₁ (by omega) ⟨by convert h₂ using 1; omega,by convert h₃ using 1; omega⟩

private theorem one_motif (d : ℕ) (hd : 0<d) :
    ∃ s : ℕ, 0<s ∧ s≤4 ∧ Free (motif d s) := by
  by_cases hsmall : d≤4
  · interval_cases d
    · exact ⟨3,by decide,by decide,small_motif (by decide)⟩
    · exact ⟨3,by decide,by decide,small_motif (by decide)⟩
    · exact ⟨4,by decide,by decide,small_motif (by decide)⟩
    · exact ⟨3,by decide,by decide,small_motif (by decide)⟩
  · refine ⟨1,by decide,by decide,?_⟩
    let D : Finset ℕ := {0,1,2}
    have hD : ∀ x ∈ D, x≤2 := by decide
    have hf : Free D := by
      intro x t ht _ _ _ hend
      have := hD _ hend
      omega
    have heq : motif d 1 = D ∪ shift d D := by
      ext x
      simp [motif, D, shift]
      tauto
    rw [heq]
    exact join_free hf hf hD hD (by omega) (by omega)

theorem starts_mono {S T : Finset ℕ} (h : S ⊆ T) (d s : ℕ) :
    starts S d s ⊆ starts T d s := by
  intro x hx
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h h₀,h h₁,h h₂,h h₃,h h₄,h h₅⟩

theorem shift_start {x d s p : ℕ} {S : Finset ℕ} (hx : x ∈ starts S d s) :
    p+x ∈ starts (shift p S) d s := by
  have move {y : ℕ} (hy : y∈S) : p+y∈shift p S := mem_image_of_mem _ hy
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨move h₀, by simpa only [add_assoc] using move h₁,
    by simpa only [add_assoc] using move h₂, by simpa only [add_assoc] using move h₃,
    by simpa only [add_assoc] using move h₄, by simpa only [add_assoc] using move h₅⟩

private theorem digit_family (Q : ℕ) :
    ∃ (D : Finset ℕ) (M : ℕ), Free D ∧ (∀ x ∈ D, x≤M) ∧
      ∀ d : ℕ, 0<d → d≤Q → ∃ s : ℕ, 0<s ∧ s≤4 ∧ (starts D d s).Nonempty := by
  induction Q with
  | zero => exact ⟨∅,0,by simp [Free],by simp,by omega⟩
  | succ q ih =>
    obtain ⟨D,M,hD,hm,hold⟩ := ih
    obtain ⟨s,hs,hs₄,hf⟩ := one_motif (q+1) (by omega)
    let T := motif (q+1) s
    let V := q+1+2*s
    let p := 2*M+V+1
    have hV (x) (hx : x∈T) : x≤V := by
      simp only [T,motif,mem_insert,mem_singleton] at hx
      dsimp [V]
      omega
    refine ⟨D ∪ shift p T,p+V,join_free hD hf hm hV (by dsimp [p]; omega)
      (by dsimp [p]; omega),?_,?_⟩
    · intro x hx
      rcases mem_union.mp hx with hi|hi
      · have := hm _ hi
        dsimp [p]
        omega
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
        exact Nat.add_le_add_left (hV _ hy) _
    · intro d hd hq
      by_cases old : d≤q
      · obtain ⟨b,hb,hb₄,z,hz⟩ := hold d hd old
        exact ⟨b,hb,hb₄,z,starts_mono subset_union_left d b hz⟩
      · obtain rfl : d=q+1 := by omega
        exact ⟨s,hs,hs₄,p+0,starts_mono subset_union_right _ _
          (shift_start (p:=p) (motif_start _ _))⟩

private theorem high_mono {K a b i j : ℕ} (hj : j < K) (h : K*a+i ≤ K*b+j) : a ≤ b := by
  by_contra! bad
  have step := Nat.mul_le_mul_left K (show b+1≤a from bad)
  rw [Nat.mul_succ] at step
  omega

def liftDigits (K : ℕ) (U D : Finset ℕ) :=
  (U ×ˢ D).image (fun w => K*w.1+w.2)

private theorem unpack {K x : ℕ} {U D : Finset ℕ} (hx : x ∈ liftDigits K U D) :
    ∃ u∈U, ∃ v∈D, K*u+v=x := by
  obtain ⟨⟨u,v⟩,hw,he⟩ := mem_image.mp hx
  exact ⟨u,(mem_product.mp hw).1,v,(mem_product.mp hw).2,he⟩

theorem lift_free {K M : ℕ} (hK : 2*M<K) {U D : Finset ℕ}
    (bound : ∀ x∈D, x≤M) (hU : Free U) (hD : Free D) : Free (liftDigits K U D) := by
  intro x t ht h₀ h₁ h₂ h₃
  obtain ⟨a,ha,i,hi,e₀⟩ := unpack h₀
  obtain ⟨b,hb,j,hj,e₁⟩ := unpack h₁
  obtain ⟨c,hc,k,hk,e₂⟩ := unpack h₂
  obtain ⟨f,hf,l,hl,e₃⟩ := unpack h₃
  have midpoint {a b c i j k : ℕ} (mi : i∈D) (mj : j∈D) (mk : k∈D)
      (he : (K*a+i)+(K*c+k) = (K*b+j)+(K*b+j)) : a+c = 2*b := by
    have eql : K*(a+c)+(i+k) = K*(2*b)+2*j := by
      calc K*(a+c)+(i+k) = (K*a+i)+(K*c+k) := by ring
           _ = (K*b+j)+(K*b+j) := he
           _ = K*(2*b)+2*j := by ring
    have ib := bound _ mi
    have jb := bound _ mj
    have kb := bound _ mk
    exact Nat.le_antisymm (high_mono (by omega) eql.le) (high_mono (by omega) eql.ge)
  have abc : a+c=2*b := midpoint hi hj hk (by omega)
  have bcf : b+f=2*c := midpoint hj hk hl (by omega)
  have jmax := bound _ hj
  have hab : a≤b := high_mono (show j<K by omega) (show K*a+i≤K*b+j by omega)
  by_cases heq : a=b
  · subst b
    have hca : c=a := by omega
    have hfa : f=a := by omega
    subst c f
    exact hD i t ht hi (by convert hj using 1; omega)
      (by convert hk using 1; omega) (by convert hl using 1; omega)
  · exact hU a (b-a) (by omega) ha (by convert hb using 1; omega)
      (by convert hc using 1; omega) (by convert hf using 1; omega)

private theorem populated {U D : Finset ℕ} {K d s z : ℕ} (hK : 0<K)
    (hz : z∈starts D d s) : U.card ≤ (starts (liftDigits K U D) d s).card := by
  have incl (u) (hu : u∈U) : shift (K*u) D ⊆ liftDigits K U D := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩
  apply card_le_card_of_injOn (fun u => K*u+z)
  · intro u hu
    exact starts_mono (incl u hu) _ _ (shift_start hz)
  · intro u _ v _ h
    change K*u+z=K*v+z at h
    exact Nat.eq_of_mul_eq_mul_left hK (Nat.add_right_cancel h)

theorem free_iff {S : Finset ℕ} : Free S ↔ (S : Set ℕ).IsAPOfLengthFree 4 := by
  constructor
  · intro hS
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (k:=4) (by decide)
    rintro ⟨x,t,ht,h⟩
    apply hS x t ht
    · simpa using h 0 (by decide)
    · simpa using h 1 (by decide)
    · exact h 2 (by decide)
    · exact h 3 (by decide)
  · intro hS x t ht h₀ h₁ h₂ h₃
    apply OMA.R_Erdos142_erdos_142_variants_lower_R2.no_positive_step (k:=4) (by decide) hS
    exact ⟨x,t,ht,fun i hi => by interval_cases i <;> simp_all⟩

/-- A radix large enough to avoid carries in midpoint equations preserves
four-progression-freeness of both digits. -/
theorem digit_product_free {K M : ℕ} (hK : 2*M<K) {U D : Finset ℕ}
    (bound : ∀ x∈D, x≤M) (hU : (U : Set ℕ).IsAPOfLengthFree 4)
    (hD : (D : Set ℕ).IsAPOfLengthFree 4) : (liftDigits K U D : Set ℕ).IsAPOfLengthFree 4 :=
  free_iff.mp (lift_free hK bound (free_iff.mpr hU) (free_iff.mpr hD))

/-- Every pattern appearing even once in the low digits has at least one start
per member of an extremal set at scale N in the combined construction. -/
theorem lift_to_extremizer (N M : ℕ) (D : Finset ℕ) (hD : Free D) (bound : ∀ x∈D, x≤M) :
    ∃ A : Finset ℕ, A ⊆ Icc 1 ((2*M+1)*(N+1)) ∧ (A : Set ℕ).IsAPOfLengthFree 4 ∧
      ∀ d s : ℕ, (starts D d s).Nonempty → Erdos142.r 4 N ≤ (starts A d s).card := by
  let K := 2*M+1
  have hK : 2*M<K := by dsimp [K]; omega
  have kpos : 0<K := by omega
  obtain ⟨U,hU,hu,he⟩ :=
    OMA.R_Erdos142_erdos_142_variants_lower_R2.extremizer (k:=4) (by decide) N
  refine ⟨liftDigits K U D,?_,digit_product_free hK bound hu (free_iff.mp hD),?_⟩
  · intro x hx
    obtain ⟨u,hm,v,hv,rfl⟩ := unpack hx
    obtain ⟨lo,up⟩ := mem_Icc.mp (hU hm)
    have low := Nat.mul_le_mul_left K lo
    have high := Nat.mul_le_mul_left K up
    have bv := bound _ hv
    rw [Nat.mul_one] at low
    change K*u+v ∈ Icc 1 (K*(N+1))
    rw [Nat.mul_succ]
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · rintro d s ⟨z,hz⟩
    exact he ▸ populated kpos hz

/-- For every fixed finite menu of positive displacements, one set realizes
the entire menu. The spacing for each displacement is at most four. -/
theorem finite_shift_lower (Q : ℕ) :
    ∃ C : ℕ, 0<C ∧ ∀ N : ℕ, ∃ A : Finset ℕ, A ⊆ Icc 1 (C*(N+1)) ∧
      (A : Set ℕ).IsAPOfLengthFree 4 ∧ ∀ d : ℕ, 0<d → d≤Q →
      ∃ s : ℕ, 0<s ∧ s≤4 ∧ Erdos142.r 4 N ≤ (starts A d s).card := by
  obtain ⟨D,M,hD,bound,all⟩ := digit_family Q
  refine ⟨2*M+1,by omega,?_⟩
  intro N
  obtain ⟨A,ha,hf,hc⟩ := lift_to_extremizer N M D hD bound
  refine ⟨A,ha,hf,?_⟩
  intro d hd hq
  obtain ⟨s,hs,hb,hw⟩ := all d hd hq
  exact ⟨s,hs,hb,hc d s hw⟩

/-- Bounded motifs can be translated into one four-free set. For any fixed
number of motifs the output width grows linearly with the common width bound. -/
theorem amalgamate_bounded (V : ℕ) (pieces : List (Finset ℕ))
    (hfree : ∀ T∈pieces, Free T) (bound : ∀ T∈pieces, ∀ x∈T, x≤V) :
    ∃ D : Finset ℕ, Free D ∧ (∀ x∈D, x≤(2*V+1)*(2^pieces.length-1)) ∧
      ∀ T∈pieces, ∃ p : ℕ, shift p T ⊆ D := by
  have build (L : List (Finset ℕ)) (hf : ∀ T∈L, Free T)
      (hb : ∀ T∈L, ∀ x∈T, x≤V) :
      ∃ (D : Finset ℕ) (M : ℕ), Free D ∧ (∀ x∈D, x≤M) ∧
        M+(2*V+1)=(2*V+1)*2^L.length ∧ ∀ T∈L, ∃ p : ℕ, shift p T ⊆ D := by
    induction L with
    | nil => exact ⟨∅,0,by simp [Free],by simp,by simp,by simp⟩
    | cons T tail ih =>
      obtain ⟨E,M,hE,hM,cap,inc⟩ :=
        ih (fun R hr => hf R (by simp [hr])) (fun R hr => hb R (by simp [hr]))
      have hT := hb T (by simp)
      let p := 2*M+V+1
      refine ⟨E ∪ shift p T,p+V,join_free hE (hf T (by simp)) hM hT
        (by dsimp [p]; omega) (by dsimp [p]; omega),?_,?_,?_⟩
      · intro x hx
        rcases mem_union.mp hx with hi|hi
        · have := hM _ hi
          dsimp [p]
          omega
        · obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
          exact Nat.add_le_add_left (hT _ hz) _
      · calc p+V+(2*V+1) = 2*(M+(2*V+1)) := by dsimp [p]; ring
             _ = (2*V+1)*2^(T::tail).length := by rw [cap]; simp only [List.length_cons, pow_succ]; ring
      · intro R hr
        rcases List.mem_cons.mp hr with rfl | htail
        · exact ⟨p,subset_union_right⟩
        · obtain ⟨z,hz⟩ := inc R htail
          exact ⟨z,hz.trans subset_union_left⟩
  obtain ⟨E,M,hE,hM,cap,inc⟩ := build pieces hfree bound
  refine ⟨E,hE,?_,inc⟩
  intro x hx
  have := hM _ hx
  rw [Nat.mul_sub_one]
  omega

end Erdos142ShiftFamily
