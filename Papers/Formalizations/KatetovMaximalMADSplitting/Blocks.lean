import Formalizations.KatetovMaximalMADSplitting.MapClasses

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set
open MADTheory

/-- The concrete data from the chosen orthogonal sparse set in Lemma 2.
The existence of such data is a separate selection obligation. -/
structure ExtensionData (P : Submonoid MapClass) (M : MapSystem P) where
  compatible : ∀ p : P, M.repr p = p.val.repr
  seeds : Set (Set ℕ)
  seedAD : SeedIndependent M seeds
  g : MapClass
  orthog : range g.repr ∈ Orthogonal (ReducedFamily M seeds)
  decides : ∀ p : P, AlmostSubset (range g.repr) (range (M.repr p)) ∨
    (range g.repr ∩ range (M.repr p)).Finite
  sparse : ∀ p : P, AlmostSubset (range g.repr) (range (M.repr p)) →
    ∃ N, ∀ n ≥ N, M.repr p n < g.repr n
  independent : ∀ p q : P, p ≠ q →
    ((M.repr p ⁻¹' range g.repr) ∩ (M.repr q ⁻¹' range g.repr)).Finite

variable {P : Submonoid MapClass} {M : MapSystem P} (D : ExtensionData P M)

def ExtensionData.active (w : P) : Prop :=
  AlmostSubset (range D.g.repr) (range (M.repr w))

noncomputable def ExtensionData.h (w : P) (hw : D.active w) : MapClass :=
  (MapClass.factor_sparse D.g w.val (by simpa [active,D.compatible] using hw)
    (by simpa [D.compatible] using D.sparse w hw)).choose

theorem ExtensionData.factor (w : P) (hw : D.active w) :
    w.val * D.h w hw = D.g :=
  (MapClass.factor_sparse D.g w.val (by simpa [active,D.compatible] using hw)
    (by simpa [D.compatible] using D.sparse w hw)).choose_spec

theorem ExtensionData.h_range (w : P) (hw : D.active w) :
    SetEqFin (range (D.h w hw).repr) (M.repr w ⁻¹' range D.g.repr) := by
  simpa only [D.compatible w] using MapClass.range_factor D.g w.val (D.h w hw) (D.factor w hw)

theorem ExtensionData.active_one : D.active 1 := by
  unfold active
  rw [D.compatible]
  exact (almostSubset_of_subset (subset_univ _)).trans MapClass.range_one.2

theorem ExtensionData.active_left {u v : P} (huv : D.active (u*v)) :
    D.active u := by
  unfold active at *
  apply huv.trans
  rw [D.compatible,D.compatible]
  exact (MapClass.range_mul u.val v.val).1.trans (almostSubset_of_subset (image_subset_range _ _))

theorem ExtensionData.h_factor {u v : P} (huv : D.active (u*v)) :
    D.h u (D.active_left huv) = v.val * D.h (u*v) huv := by
  apply MapClass.left_cancel u.val
  have h := D.factor (u*v) huv
  change (u.val*v.val) * D.h (u*v) huv = D.g at h
  rw [← mul_assoc,h,D.factor]

/-- A block is a reduced numerator/active-denominator pair. -/
structure Block where
  numerator : P
  denominator : P
  active : D.active denominator
  reduced : Reduced M numerator denominator

noncomputable def Block.map (b : Block D) : MapClass :=
  b.numerator.val * D.h b.denominator b.active

theorem Block.range_eq (b : Block D) :
    SetEqFin (range b.map.repr) (ReducedImage M b.numerator b.denominator (range D.g.repr)) := by
  unfold Block.map ReducedImage
  rw [D.compatible b.numerator]
  exact (MapClass.range_mul b.numerator.val (D.h b.denominator b.active)).trans
    ((D.h_range b.denominator b.active).image b.numerator.val.repr)

theorem ExtensionData.singleton_independent : SeedIndependent M {range D.g.repr} := by
  intro A hA B hB q r hn
  have eA := mem_singleton_iff.mp hA
  have eB := mem_singleton_iff.mp hB
  subst A B
  exact D.independent q r (hn.resolve_left (not_not_intro rfl))

theorem Block.range_disjoint {b c : Block D} (hne : b ≠ c) :
    (range b.map.repr ∩ range c.map.repr).Finite := by
  by_contra hi
  have hInf := not_finite.mp hi
  have h := SetEqFin.infinite_iff (SetEqFin.inter (b.range_eq) (c.range_eq)) |>.mp hInf
  have hR : (range (M.repr b.numerator) ∩ range (M.repr c.numerator)).Infinite :=
    h.mono (by
      intro n hn
      change n ∈ ReducedImage M b.numerator b.denominator (range D.g.repr) ∩
        ReducedImage M c.numerator c.denominator (range D.g.repr) at hn
      exact ⟨image_subset_range _ _ hn.1,image_subset_range _ _ hn.2⟩)
  apply hne
  rcases M.compare b.numerator c.numerator hR with ⟨t,ht⟩ | ⟨t,ht⟩
  · obtain ⟨h₁,h₂,_⟩ := reduced_overlap_factor M D.singleton_independent
      (mem_singleton _) (mem_singleton _) b.reduced ht (by simpa [inter_comm] using h)
    cases b with
    | mk bp bw ba br =>
      cases c with
      | mk cp cw ca cr =>
        change cp = bp at h₁
        change cw = bw at h₂
        subst cp cw
        rfl
  · obtain ⟨h₁,h₂,_⟩ := reduced_overlap_factor M D.singleton_independent
      (mem_singleton _) (mem_singleton _) c.reduced ht h
    cases b with
    | mk bp bw ba br =>
      cases c with
      | mk cp cw ca cr =>
        change bp = cp at h₁
        change bw = cw at h₂
        subst bp bw
        rfl

/-- Every numerator/active-denominator pair reduces to a block in the old
monoid, with exactly the same new map class. -/
theorem ExtensionData.reduce (p w : P) (hw : D.active w) :
    ∃ b : Block D, p.val * D.h w hw = b.map := by
  obtain ⟨p',w',hp,hw'⟩ := M.gcd_divides p w
  let d := M.gcd p w
  have hwa : D.active w' := D.active_left (v := d) (by
    change D.active (w' * M.gcd p w)
    rw [← hw']
    exact hw)
  have hr : Reduced M p' w' := by
    have hd := M.gcd_mul_right p' w' d
    have he : M.gcd (p'*d) (w'*d) = d := by
      rw [← hp,← hw']
    rw [he] at hd
    have h := M.right_cancel 1 (M.gcd p' w') d (by simpa only [one_mul] using hd)
    exact h.symm
  refine ⟨⟨p',w',hwa,hr⟩,?_⟩
  have h : D.h w' hwa = d.val * D.h w hw := by
    apply MapClass.left_cancel w'.val
    have hf := D.factor w hw
    have hf' := D.factor w' hwa
    change w.val * D.h w hw = D.g at hf
    have he : w.val = w'.val * d.val := congrArg Subtype.val hw'
    rw [← mul_assoc,← he,hf,hf']
  change p.val * D.h w hw = p'.val * D.h w' hwa
  have hp' : p.val = p'.val * d.val := congrArg Subtype.val hp
  rw [hp',mul_assoc,← h]


theorem Block.map_injective : Function.Injective (Block.map D) := by
  intro b c he
  by_contra hne
  have hf := Block.range_disjoint D hne
  rw [he,inter_self] at hf
  exact (infinite_range_of_injective (MapClass.strictMono_repr c.map).injective) hf

theorem Block.left_mul (r : P) (b : Block D) :
    ∃ b' : Block D, r.val * b.map = b'.map := by
  obtain ⟨b',hb⟩ := D.reduce (r*b.numerator) b.denominator b.active
  exact ⟨b',by simpa only [Block.map,Submonoid.coe_mul,mul_assoc] using hb⟩

/-- Comparison of the actual map class of a block with an old map,
using overlap of ranges. -/
theorem Block.compare_old (r : P) (b : Block D)
    (hi : (range r.val.repr ∩ range b.map.repr).Infinite) :
    ∃ b' : Block D, b.map = r.val * b'.map := by
  have hI := SetEqFin.infinite_iff (SetEqFin.inter
    (⟨AlmostSubset.refl _,AlmostSubset.refl _⟩ : SetEqFin (range r.val.repr) (range r.val.repr))
    b.range_eq) |>.mp hi
  have hR : (range (M.repr r) ∩ range (M.repr b.numerator)).Infinite := by
    rw [D.compatible r]
    exact hI.mono (by
      intro n hn
      change n ∈ range r.val.repr ∩ ReducedImage M b.numerator b.denominator (range D.g.repr) at hn
      exact ⟨hn.1,image_subset_range _ _ hn.2⟩)
  rcases M.compare r b.numerator hR with ⟨t,ht⟩|⟨t,ht⟩
  · -- r = p*t
    have hr : SetEqFin (range r.val.repr) (b.numerator.val.repr '' range t.val.repr) := by
      have he : r.val = b.numerator.val * t.val := congrArg Subtype.val ht
      rw [he]
      exact MapClass.range_mul _ _
    have hx := SetEqFin.infinite_iff (SetEqFin.inter hr b.range_eq) |>.mp hi
    change (b.numerator.val.repr '' range t.val.repr ∩
      M.repr b.numerator '' (M.repr b.denominator ⁻¹' range D.g.repr)).Infinite at hx
    rw [D.compatible b.numerator,← image_inter b.numerator.val.strictMono_repr.injective] at hx
    have hh : (range t.val.repr ∩ (M.repr b.denominator ⁻¹' range D.g.repr)).Infinite :=
      Infinite.of_image _ hx
    have hpre : (t.val.repr ⁻¹' (M.repr b.denominator ⁻¹' range D.g.repr)).Infinite := by
      by_contra hc
      apply hh
      apply ((not_infinite.mp hc).image t.val.repr).subset
      rintro _ ⟨⟨z,rfl⟩,hz⟩
      exact ⟨z,hz,rfl⟩
    rw [← D.compatible t] at hpre
    have hpre' := (SetEqFin.infinite_iff (M.mul_preimage b.denominator t _)).mpr hpre
    have hwt : D.active (b.denominator*t) := by
      rcases D.decides (b.denominator*t) with h|h
      · exact h
      · exfalso
        apply hpre'
        have h' := h.preimage (M.injective (b.denominator*t)).injOn
        exact h'.subset (fun n hn => ⟨hn,mem_range_self _⟩)
    have he := D.h_factor hwt
    obtain ⟨b',hb'⟩ := D.reduce 1 (b.denominator*t) hwt
    refine ⟨b',?_⟩
    change b.numerator.val * D.h b.denominator b.active = r.val * b'.map
    have hb : r.val = b.numerator.val * t.val := congrArg Subtype.val ht
    rw [hb,mul_assoc,he]
    -- the denominator factor is precisely the block with numerator 1
    simpa only [Submonoid.coe_one,one_mul] using congrArg (b.numerator.val * ·)
      (congrArg (t.val * ·) hb')
  · obtain ⟨b',hb'⟩ := D.reduce t b.denominator b.active
    refine ⟨b',?_⟩
    change b.numerator.val * D.h b.denominator b.active = r.val * b'.map
    have hb : b.numerator.val = r.val * t.val := congrArg Subtype.val ht
    rw [hb,mul_assoc,hb']


theorem MapClass.mul_eq_one_right {p q : MapClass} (h : p*q = 1) : q = 1 := by
  by_contra hn
  obtain ⟨N,hN⟩ := MapClass.noFixed hn
  have hmul := MapClass.mul_repr p q
  rw [h] at hmul
  have he := TailEq.trans MapClass.one_repr.symm hmul
  obtain ⟨K,hK⟩ := he.bddAbove
  let n := max N K + 1
  have hn' : N ≤ n := by dsimp [n]; omega
  have hge : ∀ n, n ≤ p.repr n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have hlt : p.repr n < p.repr (n+1) := p.strictMono_repr (Nat.lt_succ_self n)
      change n+1 ≤ p.repr (n+1)
      omega
  have hd : n ≠ p.repr (q.repr n) := Nat.ne_of_lt ((hN n hn').trans_le (hge _))
  have hb := hK (show n ∈ {i | id i ≠ (p.repr ∘ q.repr) i} from hd)
  dsimp [n] at hb
  omega

theorem MapClass.mul_eq_one_left {p q : MapClass} (h : p*q = 1) : p = 1 := by
  simpa [MapClass.mul_eq_one_right h] using h

theorem ExtensionData.h_ne_one (w : P) (hw : D.active w) : D.h w hw ≠ 1 := by
  intro he
  have h := D.factor w hw
  rw [he,mul_one] at h
  obtain ⟨N,hN⟩ := D.sparse w hw
  rw [D.compatible,h] at hN
  exact (lt_irrefl _ (hN N le_rfl))

theorem Block.ne_one (b : Block D) : b.map ≠ 1 := by
  intro h
  exact D.h_ne_one b.denominator b.active (MapClass.mul_eq_one_right h)

theorem Block.range_orthogonal (b : Block D) :
    range b.map.repr ∈ Orthogonal (ReducedFamily M D.seeds) := by
  have hq := orthogonal_generated_iff.mpr D.orthog
  intro a ha
  have hsmall : InIdeal (ReducedFamily M D.seeds) (M.repr b.numerator ⁻¹' a) :=
    reducedFamily_preimage M D.seeds b.numerator (inIdeal_of_mem ha)
  have hsmall' := reducedFamily_image M D.seeds b.denominator hsmall
  have hfin : ((M.repr b.denominator ⁻¹' range D.g.repr) ∩
      (M.repr b.numerator ⁻¹' a)).Finite := by
    apply Finite.of_finite_image (f := M.repr b.denominator)
      _ (M.injective b.denominator).injOn
    apply (hq (M.repr b.denominator '' (M.repr b.numerator ⁻¹' a)) hsmall').subset
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨hn.1,⟨n,hn.2,rfl⟩⟩
  have him : (ReducedImage M b.numerator b.denominator (range D.g.repr) ∩ a).Finite := by
    unfold ReducedImage
    rw [← image_inter_preimage]
    exact hfin.image _
  have he := SetEqFin.inter b.range_eq
    (⟨AlmostSubset.refl a,AlmostSubset.refl a⟩ : SetEqFin a a)
  exact not_infinite.mp (fun hi => (SetEqFin.infinite_iff he).mp hi him)

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
