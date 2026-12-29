import InfinitaryCombinatorics.MAD.KatetovMaximal
import InfinitaryCombinatorics.MAD.Escape

/-! Algebraic layer of the Katětov-maximal MAD splitting construction.
All map identities are modulo a finite domain error, and the representatives are
total strictly increasing injections of naturals. This permits changing the finite
initial segment of a cofinite-domain increasing injection. -/

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set
open MADTheory

def TailEq (f g : ℕ → ℕ) : Prop := {n | f n ≠ g n}.Finite

def SetEqFin (a b : Set ℕ) : Prop := AlmostSubset a b ∧ AlmostSubset b a

theorem TailEq.symm {f g : ℕ → ℕ} (h : TailEq f g) : TailEq g f := by
  simpa [TailEq, ne_comm] using h

theorem TailEq.trans {f g h : ℕ → ℕ} (h₁ : TailEq f g) (h₂ : TailEq g h) : TailEq f h := by
  exact (h₁.union h₂).subset (fun n hn => by
    by_cases he : f n = g n
    · exact Or.inr (fun h' => hn (he.trans h'))
    · exact Or.inl he)

theorem SetEqFin.symm {a b : Set ℕ} (h : SetEqFin a b) : SetEqFin b a :=
  ⟨h.2, h.1⟩

theorem SetEqFin.trans {a b c : Set ℕ} (h₁ : SetEqFin a b) (h₂ : SetEqFin b c) :
    SetEqFin a c := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

theorem SetEqFin.infinite_iff {a b : Set ℕ} (h : SetEqFin a b) :
    a.Infinite ↔ b.Infinite :=
  ⟨h.1.infinite, h.2.infinite⟩

theorem SetEqFin.inter {a b c d : Set ℕ} (h₁ : SetEqFin a b) (h₂ : SetEqFin c d) :
    SetEqFin (a ∩ c) (b ∩ d) := by
  constructor
  · exact (h₁.1.union h₂.1).subset (fun n hn => by
      by_cases hb : n ∈ b
      · exact Or.inr ⟨hn.1.2, fun hd => hn.2 ⟨hb, hd⟩⟩
      · exact Or.inl ⟨hn.1.1, hb⟩)
  · exact (h₁.2.union h₂.2).subset (fun n hn => by
      by_cases ha : n ∈ a
      · exact Or.inr ⟨hn.1.2, fun hc => hn.2 ⟨ha, hc⟩⟩
      · exact Or.inl ⟨hn.1.1, ha⟩)

theorem TailEq.preimage {f g : ℕ → ℕ} (h : TailEq f g) (A : Set ℕ) :
    SetEqFin (f ⁻¹' A) (g ⁻¹' A) := by
  constructor <;> apply h.subset <;> intro n hn <;> intro he <;>
    exact hn.2 (by simpa only [mem_preimage, he] using hn.1)

theorem TailEq.image {f g : ℕ → ℕ} (h : TailEq f g) (A : Set ℕ) :
    SetEqFin (f '' A) (g '' A) := by
  constructor
  · apply ((show {n | f n ≠ g n}.Finite from h).image f).subset
    rintro n ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,fun he => hn ⟨x,hx,he.symm⟩,rfl⟩
  · apply ((show {n | f n ≠ g n}.Finite from h).image g).subset
    rintro n ⟨⟨x,hx,rfl⟩,hn⟩
    exact ⟨x,fun he => hn ⟨x,hx,he⟩,rfl⟩

theorem SetEqFin.image {a b : Set ℕ} (h : SetEqFin a b) (f : ℕ → ℕ) :
    SetEqFin (f '' a) (f '' b) := by
  constructor
  · exact (h.1.image f).subset (by rintro _ ⟨⟨x,hx,rfl⟩,hn⟩; exact ⟨x,⟨hx,fun hb => hn ⟨x,hb,rfl⟩⟩,rfl⟩)
  · exact (h.2.image f).subset (by rintro _ ⟨⟨x,hx,rfl⟩,hn⟩; exact ⟨x,⟨hx,fun ha => hn ⟨x,ha,rfl⟩⟩,rfl⟩)

theorem SetEqFin.preimage {a b : Set ℕ} (h : SetEqFin a b) {f : ℕ → ℕ}
    (hf : Function.Injective f) : SetEqFin (f ⁻¹' a) (f ⁻¹' b) := by
  exact ⟨h.1.preimage hf.injOn,h.2.preimage hf.injOn⟩

/-- All the hypotheses of manuscript §1, on representatives of abstract map classes.
The multiplication and equality here are the actual monoid operations on classes,
not finite-point representative equality. -/
structure MapSystem (P : Type) [Monoid P] where
  repr : P → ℕ → ℕ
  strictMono : ∀ p, StrictMono (repr p)
  one_repr : TailEq (repr 1) id
  mul_repr : ∀ p q, TailEq (repr (p * q)) (repr p ∘ repr q)
  faithful : ∀ p q, TailEq (repr p) (repr q) → p = q
  noFixed : ∀ p, p ≠ 1 → ∃ N, ∀ n ≥ N, n < repr p n
  compare : ∀ p q, (range (repr p) ∩ range (repr q)).Infinite →
    (∃ r, p = q * r) ∨ (∃ r, q = p * r)
  gcd : P → P → P
  gcd_divides : ∀ p q, ∃ p' q', p = p' * gcd p q ∧ q = q' * gcd p q
  gcd_greatest : ∀ p q d, (∃ p', p = p' * d) → (∃ q', q = q' * d) →
    ∃ t, gcd p q = t * d

variable {P : Type} [Monoid P] (M : MapSystem P)

def Reduced (p q : P) : Prop := M.gcd p q = 1

def SeedIndependent (S : Set (Set ℕ)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ q r : P, A ≠ B ∨ q ≠ r →
    ((M.repr q ⁻¹' A) ∩ (M.repr r ⁻¹' B)).Finite

def ReducedImage (p q : P) (A : Set ℕ) : Set ℕ :=
  M.repr p '' (M.repr q ⁻¹' A)

/-- Infinite reduced images, the generating family of manuscript §1. -/
def ReducedFamily (S : Set (Set ℕ)) : Set (Set ℕ) :=
  {a | a.Infinite ∧ ∃ p q : P, ∃ A ∈ S, Reduced M p q ∧ a = ReducedImage M p q A}

theorem MapSystem.injective (p : P) : Function.Injective (M.repr p) :=
  (M.strictMono p).injective

theorem MapSystem.mul_image (p q : P) (A : Set ℕ) :
    SetEqFin (M.repr (p*q) '' A) (M.repr p '' (M.repr q '' A)) := by
  simpa [Function.comp_def, image_image] using (M.mul_repr p q).image A

theorem MapSystem.mul_preimage (p q : P) (A : Set ℕ) :
    SetEqFin (M.repr (p*q) ⁻¹' A) (M.repr q ⁻¹' (M.repr p ⁻¹' A)) :=
  (M.mul_repr p q).preimage A


theorem MapSystem.ge_id (p : P) (n : ℕ) : n ≤ M.repr p n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h : M.repr p n < M.repr p (n+1) := M.strictMono p (Nat.lt_succ_self n)
    change n+1 ≤ M.repr p (n+1)
    omega

theorem MapSystem.right_factor_one (M : MapSystem P) {t d : P} (h : 1 = t * d) : d = 1 := by
  by_contra hd
  obtain ⟨N, hN⟩ := M.noFixed d hd
  obtain ⟨K,hK⟩ := (M.mul_repr t d).bddAbove
  obtain ⟨L,hL⟩ := M.one_repr.bddAbove
  let n := max N (max K L) + 1
  have hn : N ≤ n := by dsimp [n]; omega
  have he : M.repr (t*d) n = M.repr t (M.repr d n) := by
    by_contra hc
    have hb := hK (show n ∈ {n | M.repr (t*d) n ≠ (M.repr t ∘ M.repr d) n} from hc)
    dsimp [n] at hb
    omega
  have hi : M.repr 1 n = n := by
    by_contra hc
    have hb := hL (show n ∈ {n | M.repr 1 n ≠ id n} from hc)
    dsimp [n] at hb
    omega
  rw [← h,hi] at he
  have ht := M.ge_id t (M.repr d n)
  have hx := hN n hn
  omega

theorem reduced_no_common_factor {p q d : P} (hr : Reduced M p q)
    (hp : ∃ t, p = t*d) (hq : ∃ t, q = t*d) : d = 1 := by
  obtain ⟨t,ht⟩ := M.gcd_greatest p q d hp hq
  exact M.right_factor_one (by rw [← ht]; exact hr.symm)


theorem reduced_overlap_factor {S : Set (Set ℕ)} (hS : SeedIndependent M S)
    {p q p' q' t : P} {A B : Set ℕ} (hA : A ∈ S) (hB : B ∈ S)
    (hr : Reduced M p' q') (ht : p' = p * t)
    (hi : (ReducedImage M p q A ∩ ReducedImage M p' q' B).Infinite) :
    p = p' ∧ q = q' ∧ A = B := by
  have H : SetEqFin (ReducedImage M p' q' B)
      (M.repr p '' (M.repr t '' (M.repr q' ⁻¹' B))) := by
    rw [ht]
    exact M.mul_image p t _
  have hI := SetEqFin.infinite_iff (SetEqFin.inter (⟨AlmostSubset.refl _, AlmostSubset.refl _⟩ : SetEqFin
      (ReducedImage M p q A) (ReducedImage M p q A)) H) |>.mp hi
  have he : (M.repr p '' (M.repr q ⁻¹' A) ∩
      M.repr p '' (M.repr t '' (M.repr q' ⁻¹' B))) =
      M.repr p '' ((M.repr q ⁻¹' A) ∩ M.repr t '' (M.repr q' ⁻¹' B)) :=
    (image_inter (M.injective p)).symm
  have hII : ((M.repr q ⁻¹' A) ∩ M.repr t '' (M.repr q' ⁻¹' B)).Infinite := by
    by_contra hc
    exact hI (by simpa [ReducedImage,he] using (not_infinite.mp hc).image (M.repr p))
  have hsub : ((M.repr t ⁻¹' (M.repr q ⁻¹' A)) ∩ (M.repr q' ⁻¹' B)).Infinite := by
    by_contra hn
    apply hII
    apply ((not_infinite.mp hn).image (M.repr t)).subset
    rintro x ⟨hx,⟨y,hy,rfl⟩⟩
    exact ⟨y,⟨hx,hy⟩,rfl⟩
  have hsub' := SetEqFin.infinite_iff (SetEqFin.inter (SetEqFin.symm (M.mul_preimage q t A))
    (⟨AlmostSubset.refl _,AlmostSubset.refl _⟩ : SetEqFin
        (M.repr q' ⁻¹' B) (M.repr q' ⁻¹' B))) |>.mp hsub
  by_cases heq : A = B ∧ q*t = q'
  · have ht1 : t = 1 := reduced_no_common_factor M hr ⟨p,ht⟩ ⟨q,heq.2.symm⟩
    subst t
    simp_all
  · push Not at heq
    have hne : A ≠ B ∨ q*t ≠ q' := by tauto
    exact False.elim (hsub' (hS A hA B hB (q*t) q' hne))

theorem reducedFamily_ad {S : Set (Set ℕ)} (hS : SeedIndependent M S) :
    ADFamily (ReducedFamily M S) := by
  refine ⟨fun a ha => ha.1, ?_⟩
  intro a ha b hb hne
  obtain ⟨_,p,q,A,hA,hr,rfl⟩ := ha
  obtain ⟨_,p',q',B,hB,hr',rfl⟩ := hb
  by_contra hi
  have hInf := not_finite.mp hi
  have hR : (range (M.repr p) ∩ range (M.repr p')).Infinite :=
    hInf.mono (by rintro x ⟨⟨y,hy,rfl⟩,⟨z,hz,h⟩⟩; exact ⟨mem_range_self _,⟨z,h⟩⟩)
  rcases M.compare p p' hR with ⟨t,ht⟩ | ⟨t,ht⟩
  · obtain ⟨e₁,e₂,e₃⟩ := reduced_overlap_factor M hS hB hA hr ht (by simpa [inter_comm] using hInf)
    exact hne (by rw [e₁,e₂,e₃])
  · obtain ⟨e₁,e₂,e₃⟩ := reduced_overlap_factor M hS hA hB hr' ht hInf
    exact hne (by rw [e₁,e₂,e₃])


theorem ideal_almost_mono {D : Set (Set ℕ)} {a b : Set ℕ}
    (h : InIdeal D b) (hab : AlmostSubset a b) : InIdeal D a := by
  rcases h with ⟨F,hF,hFD,hb⟩
  exact ⟨F,hF,hFD,hab.trans hb⟩

theorem reducedImage_small (S : Set (Set ℕ)) (p q : P) {A : Set ℕ} (hA : A ∈ S) :
    InIdeal (ReducedFamily M S) (ReducedImage M p q A) := by
  obtain ⟨p',q',hp,hq⟩ := M.gcd_divides p q
  let d := M.gcd p q
  have hr : Reduced M p' q' := by
    -- A second common suffix would give a larger right divisor of p,q.
    obtain ⟨u,v,hu,hv⟩ := M.gcd_divides p' q'
    let e := M.gcd p' q'
    have hp' : p = u * (e*d) := by rw [hp,hu,mul_assoc]
    have hq' : q = v * (e*d) := by rw [hq,hv,mul_assoc]
    obtain ⟨t,ht⟩ := M.gcd_greatest p q (e*d) ⟨u,hp'⟩ ⟨v,hq'⟩
    have hprod : d = (t*e)*d := by simpa only [mul_assoc] using ht
    -- Right cancellation for eventual representatives follows from comparison
    -- and the fact that distinct maps cannot agree infinitely often.
    suffices hc : t*e = 1 by
      unfold Reduced
      exact M.right_factor_one hc.symm
    -- Compare the ranges of the two left factors on infinitely many inputs.
    have hfix : TailEq (M.repr d) (M.repr (t*e) ∘ M.repr d) := by
      simpa only [← hprod] using M.mul_repr (t*e) d
    by_contra hn
    obtain ⟨N,hN⟩ := M.noFixed (t*e) hn
    obtain ⟨K,hK⟩ := hfix.bddAbove
    let n := max N K + 1
    have hnn : N ≤ M.repr d n := by
      have hg := M.ge_id d n
      have hnN : N ≤ n := by dsimp [n]; omega
      exact hnN.trans hg
    have hneq : n ∈ {n | M.repr d n ≠ (M.repr (t*e) ∘ M.repr d) n} :=
      Nat.ne_of_lt (hN _ hnn)
    have hk := hK hneq
    dsimp [n] at hk
    omega
  have h₁ : SetEqFin (M.repr p '' (M.repr q ⁻¹' A))
      (M.repr p' '' (M.repr d '' (M.repr q ⁻¹' A))) := by
    rw [hp]
    exact M.mul_image p' d _
  have h₂ : SetEqFin (M.repr q ⁻¹' A)
      (M.repr d ⁻¹' (M.repr q' ⁻¹' A)) := by
    rw [hq]
    exact M.mul_preimage q' d _
  have h₃ := SetEqFin.trans h₁ (SetEqFin.image (SetEqFin.image h₂ (M.repr d)) (M.repr p'))
  apply ideal_almost_mono _ h₃.1
  apply InIdeal.mono (y := ReducedImage M p' q' A)
  · by_cases hinf : (ReducedImage M p' q' A).Infinite
    · exact inIdeal_of_mem ⟨hinf,p',q',A,hA,hr,rfl⟩
    · exact inIdeal_of_finite _ (not_infinite.mp hinf)
  · exact image_mono (image_preimage_subset _ _)


theorem reducedFamily_image_generator (S : Set (Set ℕ)) (r : P) {a : Set ℕ}
    (ha : a ∈ ReducedFamily M S) : InIdeal (ReducedFamily M S) (M.repr r '' a) := by
  obtain ⟨_,p,q,A,hA,_,rfl⟩ := ha
  apply ideal_almost_mono (reducedImage_small M S (r*p) q hA)
  exact (M.mul_image r p _).2

theorem reducedFamily_image (S : Set (Set ℕ)) (r : P) {a : Set ℕ}
    (ha : InIdeal (ReducedFamily M S) a) : InIdeal (ReducedFamily M S) (M.repr r '' a) :=
  ha.image (fun _ hx => reducedFamily_image_generator M S r hx)

theorem reducedFamily_preimage_generator (S : Set (Set ℕ)) (r : P) {a : Set ℕ}
    (ha : a ∈ ReducedFamily M S) : InIdeal (ReducedFamily M S) (M.repr r ⁻¹' a) := by
  obtain ⟨_,p,q,A,hA,_,rfl⟩ := ha
  by_cases hi : (range (M.repr r) ∩ range (M.repr p)).Infinite
  · rcases M.compare r p hi with ⟨t,ht⟩ | ⟨t,ht⟩
    · -- r = p*t
      have he : SetEqFin (M.repr r ⁻¹' ReducedImage M p q A) (M.repr (q*t) ⁻¹' A) := by
        rw [ht]
        have h := M.mul_preimage p t (ReducedImage M p q A)
        have hh : M.repr p ⁻¹' ReducedImage M p q A = M.repr q ⁻¹' A :=
          preimage_image_eq _ (M.injective p)
        rw [hh] at h
        exact h.trans (M.mul_preimage q t A).symm
      have hs := reducedImage_small M S 1 (q*t) hA
      have he' : SetEqFin (ReducedImage M 1 (q*t) A) (M.repr (q*t) ⁻¹' A) := by
        simpa [ReducedImage] using M.one_repr.image (M.repr (q*t) ⁻¹' A)
      exact ideal_almost_mono (ideal_almost_mono hs he'.2) he.1
    · -- p = r*t
      have h : SetEqFin (ReducedImage M p q A)
          (M.repr r '' (M.repr t '' (M.repr q ⁻¹' A))) := by
        rw [ht]
        exact M.mul_image r t _
      have hp := h.preimage (M.injective r)
      rw [preimage_image_eq _ (M.injective r)] at hp
      exact ideal_almost_mono (reducedImage_small M S t q hA) hp.1
  · apply inIdeal_of_finite
    apply ((not_infinite.mp hi).preimage (M.injective r).injOn).subset
    intro n hn
    refine ⟨mem_range_self _,?_⟩
    obtain ⟨i,hi,he⟩ := hn
    exact ⟨i,he⟩

theorem reducedFamily_preimage (S : Set (Set ℕ)) (r : P) {a : Set ℕ}
    (ha : InIdeal (ReducedFamily M S) a) : InIdeal (ReducedFamily M S) (M.repr r ⁻¹' a) := by
  have hm : SetIdeal.KatetovMap (generatedIdeal (ReducedFamily M S))
      (generatedIdeal (ReducedFamily M S)) (M.repr r) :=
    katetovMap_generated_iff.mpr
      ⟨fun i => inIdeal_of_finite _ (show (M.repr r ⁻¹' {i}).Finite from (finite_singleton i).preimage (M.injective r).injOn),
        fun _ hx => reducedFamily_preimage_generator M S r hx⟩
  exact hm _ ha


theorem TailEq.comp_left {f g : ℕ → ℕ} (h : TailEq f g) (k : ℕ → ℕ) :
    TailEq (k ∘ f) (k ∘ g) := h.subset (fun _ hn he => hn (congrArg k he))

theorem TailEq.comp_right {f g k : ℕ → ℕ} (h : TailEq f g) (hk : Function.Injective k) :
    TailEq (f ∘ k) (g ∘ k) := (show {n | f n ≠ g n}.Finite from h).preimage hk.injOn

theorem MapSystem.left_cancel (M : MapSystem P) (p q r : P) (he : p*q = p*r) : q = r := by
  apply M.faithful
  have hh : TailEq (M.repr p ∘ M.repr q) (M.repr p ∘ M.repr r) := by
    apply TailEq.trans (M.mul_repr p q).symm
    rw [he]
    exact M.mul_repr p r
  exact hh.subset (fun n hn he => hn (M.injective p he))

theorem MapSystem.agree_inf_eq (p q : P)
    (hi : {n | M.repr p n = M.repr q n}.Infinite) : p = q := by
  have hR : (range (M.repr p) ∩ range (M.repr q)).Infinite :=
    (hi.image (M.injective p).injOn).mono (by
      rintro _ ⟨n,hn,rfl⟩
      exact ⟨mem_range_self _,⟨n,hn.symm⟩⟩)
  rcases M.compare p q hR with ⟨t,ht⟩ | ⟨t,ht⟩
  · suffices ht1 : t = 1 by rw [ht,ht1,mul_one]
    by_contra hn
    obtain ⟨N,hN⟩ := M.noFixed t hn
    have h := M.mul_repr q t
    rw [← ht] at h
    obtain ⟨K,hK⟩ := h.bddAbove
    obtain ⟨n,hnm,hng⟩ := infinite_exists_gt hi (max N K)
    have he : M.repr p n = M.repr q (M.repr t n) := by
      by_contra hc
      have hab := hK (show n ∈ {n | M.repr p n ≠ (M.repr q ∘ M.repr t) n} from hc)
      omega
    have hx := M.injective q (hnm.symm.trans he)
    have hlt := hN n (by omega)
    omega
  · suffices ht1 : t = 1 by rw [ht,ht1,mul_one]
    by_contra hn
    obtain ⟨N,hN⟩ := M.noFixed t hn
    have h := M.mul_repr p t
    rw [← ht] at h
    obtain ⟨K,hK⟩ := h.bddAbove
    obtain ⟨n,hnm,hng⟩ := infinite_exists_gt hi (max N K)
    have he : M.repr q n = M.repr p (M.repr t n) := by
      by_contra hc
      have hab := hK (show n ∈ {n | M.repr q n ≠ (M.repr p ∘ M.repr t) n} from hc)
      omega
    have hx := M.injective p (hnm.trans he)
    have hlt := hN n (by omega)
    omega

theorem MapSystem.right_cancel (M : MapSystem P) (p q t : P) (he : p*t = q*t) : p = q := by
  have hh : TailEq (M.repr p ∘ M.repr t) (M.repr q ∘ M.repr t) := by
    apply TailEq.trans (M.mul_repr p t).symm
    rw [he]
    exact M.mul_repr q t
  apply M.agree_inf_eq
  exact ((infinite_univ.diff (show {n | (M.repr p ∘ M.repr t) n ≠
    (M.repr q ∘ M.repr t) n}.Finite from hh)).image (M.injective t).injOn).mono
    (by rintro _ ⟨n,hn,rfl⟩; simpa using hn.2)

theorem MapSystem.factor_antisymm (M : MapSystem P) {p q : P} (hp : ∃ t, p = t*q)
    (hq : ∃ t, q = t*p) : p = q := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨s,hs⟩ := hq
  have hr : q = (s*t)*q := calc
    q = s*p := hs
    _ = s*(t*q) := congrArg (s * ·) ht
    _ = (s*t)*q := (mul_assoc _ _ _).symm
  have he : 1 = s*t := M.right_cancel 1 (s*t) q (by simpa using hr)
  rw [ht,M.right_factor_one he,one_mul]

theorem MapSystem.gcd_mul_right (p q t : P) :
    M.gcd (p*t) (q*t) = M.gcd p q * t := by
  obtain ⟨a,b,ha,hb⟩ := M.gcd_divides p q
  obtain ⟨c,hc⟩ := M.gcd_greatest (p*t) (q*t) (M.gcd p q*t)
    ⟨a,by simpa only [mul_assoc] using congrArg (· * t) ha⟩
    ⟨b,by simpa only [mul_assoc] using congrArg (· * t) hb⟩
  obtain ⟨e,he⟩ := M.gcd_greatest (p*t) (q*t) t ⟨p,rfl⟩ ⟨q,rfl⟩
  obtain ⟨x,y,hx,hy⟩ := M.gcd_divides (p*t) (q*t)
  have hp : p = x*e := M.right_cancel p (x*e) t (by calc
    p*t = x * M.gcd (p*t) (q*t) := hx
    _ = x*(e*t) := congrArg (x * ·) he
    _ = (x*e)*t := (mul_assoc _ _ _).symm)
  have hq : q = y*e := M.right_cancel q (y*e) t (by calc
    q*t = y * M.gcd (p*t) (q*t) := hy
    _ = y*(e*t) := congrArg (y * ·) he
    _ = (y*e)*t := (mul_assoc _ _ _).symm)
  obtain ⟨z,hz⟩ := M.gcd_greatest p q e ⟨x,hp⟩ ⟨y,hq⟩
  exact M.factor_antisymm ⟨c,hc⟩ ⟨z,by calc
    M.gcd p q * t = (z*e)*t := congrArg (· * t) hz
    _ = z*(e*t) := mul_assoc _ _ _
    _ = z*M.gcd (p*t) (q*t) := congrArg (z * ·) he.symm⟩

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
