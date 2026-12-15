import InfinitaryCombinatorics.MAD.PsiStars

/-!
# Strong star selection thresholds

Bonanzinga–Matveev, as stated in Tsaban, Theorem 1.1. Even a
selection consisting of added points cannot evade the canonical
test: charge such a point its own threshold in that inning.
-/

namespace InfinitaryCombinatorics.TBE.PsiSpace.Stars

open Set Cardinal Invariants

noncomputable def threshold : Test → Cardinal
  | .menger => dominatingNumber
  | .hurewicz => boundingNumber

def CounterFamily (d : Test) (F : Set (ℕ → ℕ)) : Prop :=
  ∀ g : ℕ → ℕ, ∃ f ∈ F, Block d fun n => g n ≤ f n

variable {A : Set (Set ℕ)} {d : Test}

theorem threshold_bounds (d : Test) : ℵ₀ < threshold d ∧ threshold d ≤ 𝔠 := by
  cases d with
  | menger => exact ⟨aleph0_lt_boundingNumber.trans_le bounding_le_dominating,
      dominating_le_continuum⟩
  | hurewicz => exact ⟨aleph0_lt_boundingNumber,bounding_le_dominating.trans
      dominating_le_continuum⟩

theorem CounterFamily.lower {F : Set (ℕ → ℕ)} (h : CounterFamily d F) :
    threshold d ≤ #F := by
  cases d with
  | menger =>
    apply minimumSize_le (P := Dominating)
    intro g
    obtain ⟨f,hf,l⟩ := h g
    exact ⟨f,hf,0,fun n _ => l n⟩
  | hurewicz =>
    change sInf unboundedCardinals ≤ #F
    apply csInf_le'
    refine ⟨F,?_,rfl⟩
    rintro ⟨g,hg⟩
    obtain ⟨f,hf,h⟩ := h (fun n => g n + 1)
    obtain ⟨N,hN⟩ := hg f hf
    obtain ⟨n,l,m⟩ := h N
    exact Nat.not_succ_le_self _ (m.trans (hN n l))

theorem counter_family (d : Test) :
    ∃ F, CounterFamily d F ∧ #F ≤ threshold d := by
  cases d with
  | menger =>
    obtain ⟨D,dom,size⟩ := exists_minimum_dominating
    let p (x : D × ℕ) (n : ℕ) := max (x.1.val n) x.2
    refine ⟨range p,?_,mk_range_le.trans ?_⟩
    · intro g
      obtain ⟨f,m,N,hN⟩ := dom g
      obtain ⟨k,hk⟩ := ((finite_Iio N).image g).bddAbove
      refine ⟨_,mem_range_self ((⟨f,m⟩ : D),k),fun n => ?_⟩
      rcases lt_or_ge n N with l|l
      · exact le_max_of_le_right (hk (mem_image_of_mem _ l))
      exact le_max_of_le_left (hN n l)
    · have l := aleph0_lt_boundingNumber.le.trans bounding_le_dominating
      rw [mk_prod,lift_id,lift_id,mk_nat,size,mul_eq_max l le_rfl,max_eq_left l]
      exact le_rfl
  | hurewicz =>
    obtain ⟨F,hu,hc⟩ := csInf_mem unboundedCardinals_nonempty
    refine ⟨F,?_,hc.le⟩
    intro g
    by_contra bad
    refine hu ⟨g,fun f m => ?_⟩
    by_contra no
    apply bad
    refine ⟨f,m,fun N => ?_⟩
    by_contra h
    exact no ⟨N,fun n hn => le_of_not_gt fun l => h ⟨n,hn,l.le⟩⟩

theorem small_meets (h : #A < threshold d) (f : A → ℕ → ℕ) :
    ∃ g : ℕ → ℕ, ∀ a, Hit d fun n => f a n ≤ g n := by
  cases d with
  | menger =>
    obtain ⟨g,hg⟩ := small_not_dominating (D := range f) (mk_range_le.trans_lt h)
    refine ⟨g,fun a => ?_⟩
    by_contra bad
    exact hg _ (mem_range_self a) ⟨0,fun n _ => le_of_not_gt fun l => bad ⟨n,l.le⟩⟩
  | hurewicz => exact bounding_of_card_lt h f

def charge (f : A → ℕ → ℕ) (n : ℕ) : PsiSpace A → ℕ
  | nat k => k
  | point a => f a n

theorem Strong.small (h : Strong d (PsiSpace A)) : #A < threshold d := by
  by_contra! big
  obtain ⟨D,hd,size⟩ := counter_family d
  obtain ⟨e⟩ := (show Nonempty (D ↪ A) from size.trans big)
  let f := Function.extend e (fun x : D => fun n => x.val n + 1) (fun _ _ => 0)
  have eq (x : D) : f (e x) = fun n => x.val n + 1 := e.injective.extend_apply _ _ _
  obtain ⟨F,fin,hit⟩ := h _ (canonical_covers f)
  choose g hg using fun n => ((fin n).image (charge f n)).bddAbove
  obtain ⟨t,tm,bt⟩ := hd g
  let a := e ⟨t,tm⟩
  refine bt.contra (hit (point a)) ?_
  rintro n l ⟨V,m,p,y,r,s⟩
  rw [canonical_point m p] at r
  have lt : t n < f a n := by
    change t n < f (e ⟨t,tm⟩) n
    rw [eq]
    exact Nat.lt_succ_self _
  have lower : f a n ≤ charge f n y := by
    cases y with
    | nat k => exact (nat_hood.mp r).2
    | point b => rw [point_hood.mp r]; exact le_rfl
  exact lt.not_ge (lower.trans ((hg n (mem_image_of_mem _ s)).trans l))

theorem strong_of_small (ha : ∀ a ∈ A, a.Infinite) (h : #A < threshold d) :
    Strong d (PsiSpace A) := by
  intro U cover
  obtain ⟨V,f,mv,hv⟩ := cover.refine_rows
  choose r mr low using fun a : A => fun n => infinite_tail_point (ha _ a.property) (f a n)
  obtain ⟨g,hg⟩ := small_meets h r
  refine ⟨fun n => nat '' Iic (max n (g n)),fun n => (finite_Iic _).image _,?_⟩
  rintro (k|a)
  · apply hit_of_tail d k
    intro n l
    obtain ⟨W,m,w⟩ := cover.2 n (nat k)
    exact ⟨W,m,w,nat k,w,mem_image_of_mem _ (le_max_of_le_left l)⟩
  refine (hg a).mono fun n l => ⟨_,mv n a,hv n a (point_hood.mpr rfl),nat (r a n),
    hv n a (nat_hood.mpr ⟨mr a n,low a n⟩),mem_image_of_mem _ (le_max_of_le_right l)⟩

theorem strong_iff (ha : ∀ a ∈ A, a.Infinite) :
    Strong d (PsiSpace A) ↔ #A < threshold d :=
  ⟨Strong.small,strong_of_small ha⟩

theorem strong_star_menger_iff (ha : ADFamily A) :
    Strong .menger (PsiSpace A) ↔ #A < dominatingNumber :=
  strong_iff ha.1

theorem strong_star_hurewicz_iff (ha : ADFamily A) :
    Strong .hurewicz (PsiSpace A) ↔ #A < boundingNumber :=
  strong_iff ha.1

end InfinitaryCombinatorics.TBE.PsiSpace.Stars
