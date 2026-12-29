import Formalizations.PullbackSpectrumMAD.Theorems
import Formalizations.PullbackSpectrumMAD.SupportIteration

namespace PullbackSpectrumMAD
open Set Cardinal
open scoped Cardinal

def SeparatedAt {X : Type} {A : Set (Set X)} (r : SelfReduction A) (μ : Cardinal) : Prop :=
  ∃ D : Set A, #D=μ ∧ ∃ Z : Set A, #Z=Order.succ μ ∧ Z ⊆ AllHits r D ∧
    ∀ Y : Set A, Y⊆Z → #Y≤μ → ∃ N : Y→ℕ,
      ∀ a b : Y, a≠b → ∀ n : ℕ, N a≤n → N b≤n → r.π n a.val ≠ r.π n b.val

theorem separatedAt_implies_indexADS {X : Type} {A : Set (Set X)} (r : SelfReduction A)
    {μ : Cardinal} (hμ : ℵ₀≤μ) (h : SeparatedAt r μ) : IndexADS μ := by
  obtain ⟨D,hD,Z,hZ,hP,hsep⟩ := h
  exact indexADS_of_separated_P (fun a n => r.π n a) hμ Z D hZ hD
    (fun a ha n => hP ha n) hsep

theorem separation_not_global {L : Type} {π : ℕ → L → L} {D Z : Set L} {μ : Cardinal}
    (hμ : ℵ₀≤μ) (hD : #D=μ) (hZ : #Z=Order.succ μ)
    (hP : ∀ a ∈ Z, ∀ n, π n a ∈ D) :
    ¬ ∃ N : Z→ℕ, ∀ a b : Z, a≠b → ∀ n, N a≤n → N b≤n → π n a.val ≠ π n b.val := by
  rintro ⟨N,hN⟩
  let Y (n : ℕ) : Set Z := {a | N a≤n}
  have hY (n) : #(Y n)≤μ := by
    rw [← hD]
    refine card_preimage_restrict (f := fun a : Z => π n a.val) ?_ (fun a _ => hP _ a.property n)
    intro a ha b hb he
    by_contra hne
    exact hN a b hne n ha hb he
  have hAll : (⋃ n, Y n) = (Set.univ : Set Z) := by
    ext a
    exact ⟨fun _ => mem_univ _,fun _ => mem_iUnion.mpr ⟨N a,show N a≤N a from le_rfl⟩⟩
  have hcard := mk_countableUnion_le hμ hY
  rw [hAll,Cardinal.mk_univ,hZ] at hcard
  exact (not_le_of_gt (Order.lt_succ μ)) hcard

namespace OuterData
variable {I L : Type} {label : L ↪ RealCode} {seed : I ↪ RealCode} {t : I → ℤ → L}
    (O : OuterData label seed t) (eS : Source ≃ ℕ) (eT : Target ≃ ℕ)

theorem separatedAt_of_index {μ : Cardinal} (D : Set L) (hD : #D=μ)
    (X : Set I) (hX : #X=Order.succ μ)
    (hP : ∀ i ∈ X, ∀ n : ℕ, t i (n:ℤ)∈D)
    (hsep : ∀ Y : Set I, Y⊆X → #Y≤μ → ∃ N : Y→ℕ,
      ∀ a b : Y, a≠b → ∀ n : ℕ, N a≤n → N b≤n → t a.val n ≠ t b.val n) :
    SeparatedAt (O.R eS eT) μ := by
  classical
  let f : I → O.A eS eT := fun i => O.designated eS eT (i,0)
  have hf : Function.Injective f := fun a b he => congrArg Prod.fst (O.designated_inj eS eT he)
  let D' := O.labActor eS eT '' D
  let X' := f '' X
  refine ⟨D',(Cardinal.mk_image_eq (O.labActor_inj eS eT)).trans hD,
    X',(Cardinal.mk_image_eq hf).trans hX,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩ n
    rw [show f i = O.designated eS eT (i,0) from rfl,O.designated_label eS eT]
    exact ⟨_,by simpa using hP i hi n,rfl⟩
  · intro Y hY hc
    let Y0 := f ⁻¹' Y
    have hY0 : Y0⊆X := by
      intro i hi
      obtain ⟨j,hj,he⟩ := hY hi
      exact hf he ▸ hj
    have hsmall : #Y0≤μ := (card_preimage_restrict hf.injOn (fun _ hi => hi)).trans hc
    obtain ⟨N,hN⟩ := hsep Y0 hY0 hsmall
    have he (a : Y) : ∃ i : I, f i=a.val := by
      obtain ⟨i,hi,he⟩ := hY a.property
      exact ⟨i,he⟩
    let g (a : Y) : Y0 := ⟨(he a).choose,by
      change f (he a).choose ∈ Y
      rw [(he a).choose_spec]
      exact a.property⟩
    have hg (a : Y) : f (g a).val=a.val := (he a).choose_spec
    have hgi : Function.Injective g := by
      intro a b e
      apply Subtype.ext
      rw [← hg a,← hg b,e]
    refine ⟨fun a => N (g a),?_⟩
    intro a b hne n ha hb heq
    have hne' : g a ≠ g b := fun he => hne (hgi he)
    have e := hN (g a) (g b) hne' n ha hb
    apply e
    rw [← hg a,← hg b] at heq
    change (O.R eS eT).π n (O.designated eS eT ((g a).val,0)) =
      (O.R eS eT).π n (O.designated eS eT ((g b).val,0)) at heq
    rw [O.designated_label eS eT,O.designated_label eS eT] at heq
    simpa using O.labActor_inj eS eT heq

end OuterData

theorem separatedAt_transport {X Y : Type} {A : Set (Set X)} (e : X ≃ Y)
    (r : SelfReduction A) {μ : Cardinal} (h : SeparatedAt r μ) :
    SeparatedAt (transportReduction e r) μ := by
  obtain ⟨D,hD,Z,hZ,hP,hsep⟩ := h
  let q := actorEquiv e A
  refine ⟨q '' D,(Cardinal.mk_image_eq q.injective).trans hD,q '' Z,
    (Cardinal.mk_image_eq q.injective).trans hZ,?_,?_⟩
  · rintro _ ⟨a,ha,rfl⟩ n
    exact ⟨r.π n a,hP ha n,by simp [transportReduction,q]⟩
  · intro Y hY hc
    let Y0 := q ⁻¹' Y
    have hY0 : Y0⊆Z := by
      intro a ha
      obtain ⟨b,hb,he⟩ := hY ha
      exact q.injective he ▸ hb
    have hsmall : #Y0≤μ := (Cardinal.mk_preimage_equiv q Y).trans_le hc
    obtain ⟨N,hN⟩ := hsep Y0 hY0 hsmall
    let g (a : Y) : Y0 := ⟨q.symm a.val,by simp [Y0]⟩
    have gi : Function.Injective g := fun a b he => Subtype.ext (q.symm.injective (congrArg Subtype.val he))
    refine ⟨fun a => N (g a),?_⟩
    intro a b hab n ha hb he
    apply hN (g a) (g b) (fun h => hab (gi h)) n ha hb
    exact q.injective he

theorem separatedAt_of_indexADS {μ : Cardinal} (_hμ : ℵ₀≤μ) (hc : μ<𝔠)
    (h : IndexADS μ) :
    ∃ A : Set (Set ℕ), MAD A ∧ ∃ r : SelfReduction A, SeparatedAt r μ := by
  classical
  let I := Quotient.out (Order.succ μ : Cardinal)
  let L := Quotient.out μ
  obtain ⟨e,he⟩ := h
  obtain ⟨seed⟩ := realCode_embedding I ((Cardinal.mk_out _).trans_le (Order.succ_le_of_lt hc))
  obtain ⟨label⟩ := realCode_embedding L ((Cardinal.mk_out _).trans_le hc.le)
  let t : I→ℤ→L := fun i j => e i j.toNat
  obtain ⟨O⟩ := outerData_exists label seed t
  have hs := O.separatedAt_of_index fixedSourceEquiv fixedTargetEquiv (μ:=μ)
    univ (by rw [Cardinal.mk_univ,Cardinal.mk_out]) univ (by rw [Cardinal.mk_univ,Cardinal.mk_out])
    (fun _ _ _ => mem_univ _) (by
      intro Y _ hY
      obtain ⟨N,hN⟩ := he.2 Y (hY.trans_eq (Cardinal.mk_out μ).symm)
      exact ⟨N,fun a b h n ha hb e' => hN a b h n n ha hb (by simpa [t] using e')⟩)
  let A := O.A fixedSourceEquiv fixedTargetEquiv
  let r := O.R fixedSourceEquiv fixedTargetEquiv
  let q := fixedOuterEquiv
  exact ⟨imageFamily q A,⟨(O.Amad fixedSourceEquiv fixedTargetEquiv).1.image q.injective.image_injective.injOn,
      maxAD_image q (O.Amad fixedSourceEquiv fixedTargetEquiv).2⟩,
    transportReduction q r,separatedAt_transport q r hs⟩

theorem separatedAt_iff_indexADS {μ : Cardinal} (hμ : ℵ₀≤μ) (hc : μ<𝔠) :
    (∃ A : Set (Set ℕ), MAD A ∧ ∃ r : SelfReduction A, SeparatedAt r μ) ↔ IndexADS μ := by
  constructor
  · rintro ⟨A,_,r,h⟩
    exact separatedAt_implies_indexADS r hμ h
  · exact separatedAt_of_indexADS hμ hc

def AllIndexADS : Prop :=
  ∀ μ : Cardinal.{0}, ℵ₀<μ → μ<𝔠 → μ.ord.cof=ℵ₀ → IndexADS μ

/-- One and the same witness has the entire profile and every hereditary
separated jump under the standard ADS interface. -/
theorem spectrum_separated_of_allADS (h : AllIndexADS) :
    ∃ W : SpectrumWitness ℕ,
      (∀ μ : Cardinal, ℵ₀<μ → μ<𝔠 → μ.ord.cof=ℵ₀ → SeparatedAt W.r μ) ∧
      (∀ n, W.r.f n = (fixedANat : ℕ→ℕ)^[n] ∘ fixedBNat ∘
        (fixedANat.symm : ℕ→ℕ)^[n]) ∧
      Set.image fixedANat '' W.A = W.A := by
  obtain ⟨T,hT⟩ := spectrumTable_of_all_ADS h
  obtain ⟨l⟩ := realCode_embedding T.L T.label_le
  obtain ⟨s⟩ := realCode_embedding T.I T.index_le
  obtain ⟨O⟩ := outerData_exists l s T.entry
  let eS := fixedSourceEquiv
  let eT := fixedTargetEquiv
  let W : SpectrumWitness Outer := {
    A := O.A eS eT
    mad := O.Amad eS eT
    r := O.R eS eT
    card := O.Acard eS eT
    upper := O.profile_upper eS eT T.label_infinite T.upper
    maxima := O.profile_maxima eS eT T.label_infinite T.upper T.jump
    eventually_ne := O.profile_distinct eS eT T.eventually_ne
    finiteCommon := by
      obtain ⟨b,hb⟩ := T.finiteTest
      exact ⟨O.labActor eS eT b,O.profile_finiteCommon eS eT hb⟩ }
  let e := fixedOuterEquiv
  refine ⟨W.transport e,?_,?_,?_⟩
  · intro μ hμ hc hcf
    obtain ⟨D,hD,X,hX,hP,hsep⟩ := hT μ hμ hc hcf
    exact separatedAt_transport e W.r (O.separatedAt_of_index eS eT D hD X hX hP hsep)
  · intro n
    change e ∘ W.r.f n ∘ e.symm = _
    have hW : W.r.f n = (fixedAOuter : Outer→Outer)^[n] ∘ fixedBOuter ∘
        (fixedAOuter.symm : Outer→Outer)^[n] := outerF_conjugate eS eT n
    rw [hW]
    have hc := congrFun (conjugate_iterate e (fixedAOuter : Outer→Outer) n)
    have hc' := congrFun (conjugate_iterate e (fixedAOuter.symm : Outer→Outer) n)
    funext x
    have h1 := hc' x
    have h2 := hc (fixedBNat ((fixedANat.symm : ℕ→ℕ)^[n] x))
    change e ((fixedAOuter : Outer→Outer)^[n]
      (fixedBOuter ((fixedAOuter.symm : Outer→Outer)^[n] (e.symm x)))) = _
    change e ((fixedAOuter.symm : Outer→Outer)^[n] (e.symm x)) =
      (fixedANat.symm : ℕ→ℕ)^[n] x at h1
    change e ((fixedAOuter : Outer→Outer)^[n]
      (e.symm (fixedBNat ((fixedANat.symm : ℕ→ℕ)^[n] x)))) =
      (fixedANat : ℕ→ℕ)^[n] (fixedBNat ((fixedANat.symm : ℕ→ℕ)^[n] x)) at h2
    simp only [Function.comp_apply]
    rw [← h2,← h1]
    simp [fixedBNat,e]
  · have ha (a : Set ℕ) (ha : a ∈ (W.transport e).A) :
        fixedANat '' a ∈ (W.transport e).A ∧ fixedANat.symm '' a ∈ (W.transport e).A := by
      obtain ⟨b,hb,rfl⟩ := ha
      constructor
      · refine ⟨outerA fixedTargetEquiv 1 '' b,O.a_image_mem eS eT 1 hb,?_⟩
        rw [image_image,image_image]
        congr 1
        funext x
        simp [fixedANat,fixedAOuter,outerAEquiv,e]
      · refine ⟨outerA fixedTargetEquiv (-1) '' b,O.a_image_mem eS eT (-1) hb,?_⟩
        rw [image_image,image_image]
        congr 1
        funext x
        simp [fixedANat,fixedAOuter,outerAEquiv,e]
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact (ha b hb).1
    · intro h
      refine ⟨fixedANat.symm '' a,(ha a h).2,?_⟩
      rw [image_image]
      have he : (fun x => fixedANat (fixedANat.symm x))=id := funext fixedANat.apply_symm_apply
      rw [he,image_id]

end PullbackSpectrumMAD
