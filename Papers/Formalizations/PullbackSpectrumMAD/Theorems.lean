import Formalizations.PullbackSpectrumMAD.CardinalBridge

namespace PullbackSpectrumMAD
open Set Cardinal
open scoped Cardinal

/-- Exact full manuscript property, including one common finite-coordinate
label, the simultaneous P,Q maxima and eventual separation. -/
structure SpectrumWitness (X : Type) where
  A : Set (Set X)
  mad : MAD A
  r : SelfReduction A
  card : #A = 𝔠
  upper : ∀ D : Set A, ℵ₀≤#D → #(InfiniteHits r D)≤spectrumF (#D)
  maxima : ∀ θ : Cardinal, ℵ₀≤θ → θ≤𝔠 →
    ∃ D : Set A, #D=θ ∧ #(AllHits r D)=spectrumF θ ∧ #(InfiniteHits r D)=spectrumF θ
  eventually_ne : ∀ a b : A, a≠b → ∃ N : ℕ, ∀ n≥N, r.π n a ≠ r.π n b
  finiteCommon : ∃ b : A, ∀ F : Finset ℕ, (𝔠 : Cardinal)≤#{a : A | ∀ n∈F,r.π n a=b}

def HasSpectrum (X : Type) : Prop := Nonempty (SpectrumWitness X)

noncomputable def fixedSourceEquiv : Source ≃ ℕ := Classical.choice inferInstance
noncomputable def fixedTargetEquiv : Target ≃ ℕ := Classical.choice inferInstance
noncomputable def fixedOuterEquiv : Outer ≃ ℕ := Classical.choice inferInstance

noncomputable def fixedAOuter : Outer ≃ Outer := outerAEquiv fixedTargetEquiv 1
noncomputable def fixedBOuter : Outer ↪ Outer :=
  ⟨outerB fixedSourceEquiv fixedTargetEquiv,outerB_injective _ _⟩

/-- Existence of the complete actual outer tower with fixed conjugate maps.
The table is the sole input and the tower construction above derives every
AD, maximality and support obligation. -/
theorem spectrum_of_table (T : SpectrumTable) :
    ∃ W : SpectrumWitness Outer,
      (∀ n, W.r.f n = (fixedAOuter : Outer→Outer)^[n] ∘ fixedBOuter ∘
        (fixedAOuter.symm : Outer→Outer)^[n]) ∧
      ∀ (j : ℤ) (a : Set Outer), a ∈ W.A → outerA fixedTargetEquiv j '' a ∈ W.A := by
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
  refine ⟨W,?_,?_⟩
  · intro n
    exact outerF_conjugate eS eT n
  · intro j a ha
    exact O.a_image_mem eS eT j ha

def AllIndexS : Prop :=
  ∀ μ : Cardinal.{0}, ℵ₀ < μ → μ < 𝔠 → μ.ord.cof=ℵ₀ → IndexS μ

theorem fixed_spectrum_of_allIndexS (h : AllIndexS) :
    ∃ W : SpectrumWitness Outer,
      (∀ n, W.r.f n = (fixedAOuter : Outer→Outer)^[n] ∘ fixedBOuter ∘
        (fixedAOuter.symm : Outer→Outer)^[n]) ∧
      ∀ (j : ℤ) (a : Set Outer), a ∈ W.A → outerA fixedTargetEquiv j '' a ∈ W.A := by
  obtain ⟨T⟩ := spectrumTable_of_all_indexS h
  exact spectrum_of_table T

/-- Transport the actual ground family and reductions along a bijection, not
just the index table. This supplies the manuscript's literal carrier ℕ. -/
noncomputable def imageFamily {X Y : Type} (e : X ≃ Y) (A : Set (Set X)) : Set (Set Y) :=
  Set.image e '' A

noncomputable def actorEquiv {X Y : Type} (e : X ≃ Y) (A : Set (Set X)) :
    A ≃ imageFamily e A := Equiv.ofBijective
  (fun a => ⟨e '' a.val,⟨a.val,a.property,rfl⟩⟩)
  ⟨fun a b h => Subtype.ext (e.injective.image_injective (congrArg Subtype.val h)),
    fun a => by obtain ⟨b,hb,he⟩ := a.property; exact ⟨⟨b,hb⟩,Subtype.ext he⟩⟩

theorem actorEquiv_val {X Y : Type} (e : X ≃ Y) (A : Set (Set X)) (a : A) :
    (actorEquiv e A a).val = e '' a.val := rfl

theorem transport_preimage {X Y : Type} {A : Set (Set X)}
    (e : X ≃ Y) (r : SelfReduction A) (n : ℕ) (a : A) :
    (e ∘ r.f n ∘ e.symm) ⁻¹' (actorEquiv e A a).val = e '' (r.f n ⁻¹' a.val) := by
  ext x
  simp [actorEquiv_val,Function.comp_def]

noncomputable def transportReduction {X Y : Type} {A : Set (Set X)}
    (e : X ≃ Y) (r : SelfReduction A) : SelfReduction (imageFamily e A) where
  f n := e ∘ r.f n ∘ e.symm
  injective n := e.injective.comp ((r.injective n).comp e.symm.injective)
  π n a := actorEquiv e A (r.π n ((actorEquiv e A).symm a))
  infinite n a := by
    rw [← (actorEquiv e A).apply_symm_apply a,transport_preimage]
    exact (r.infinite n ((actorEquiv e A).symm a)).image e.injective.injOn
  contained n a := by
    let b := (actorEquiv e A).symm a
    have he : actorEquiv e A b = a := (actorEquiv e A).apply_symm_apply a
    have hs := almost_image e (r.contained n b)
    rw [← transport_preimage,he] at hs
    change AlmostSubset ((e ∘ r.f n ∘ e.symm) ⁻¹' a.val) (e '' (r.π n b).val)
    exact hs

theorem transported_allHits {X Y : Type} {A : Set (Set X)} (e : X ≃ Y) (r : SelfReduction A)
    (D : Set (imageFamily e A)) :
    #(AllHits (transportReduction e r) D) =
      #(AllHits r ((actorEquiv e A) ⁻¹' D)) := by
  have he : (actorEquiv e A) ⁻¹' AllHits (transportReduction e r) D =
      AllHits r ((actorEquiv e A) ⁻¹' D) := by
    ext a
    simp [AllHits,transportReduction]
  rw [← he,Cardinal.mk_preimage_equiv]

theorem transported_infiniteHits {X Y : Type} {A : Set (Set X)} (e : X ≃ Y) (r : SelfReduction A)
    (D : Set (imageFamily e A)) :
    #(InfiniteHits (transportReduction e r) D) =
      #(InfiniteHits r ((actorEquiv e A) ⁻¹' D)) := by
  have he : (actorEquiv e A) ⁻¹' InfiniteHits (transportReduction e r) D =
      InfiniteHits r ((actorEquiv e A) ⁻¹' D) := by
    ext a
    simp [InfiniteHits,transportReduction]
  rw [← he,Cardinal.mk_preimage_equiv]

noncomputable def SpectrumWitness.transport {X Y : Type} (e : X ≃ Y) (W : SpectrumWitness X) :
    SpectrumWitness Y where
  A := imageFamily e W.A
  mad := ⟨W.mad.1.image e.injective.image_injective.injOn,maxAD_image e W.mad.2⟩
  r := transportReduction e W.r
  card := (Cardinal.mk_congr (actorEquiv e W.A)).symm.trans W.card
  upper D hD := by
    rw [transported_infiniteHits]
    have h := Cardinal.mk_preimage_equiv (actorEquiv e W.A) D
    exact (W.upper _ (h.symm ▸ hD)).trans_eq (congrArg spectrumF h)
  maxima θ hθ hc := by
    obtain ⟨D,hD,hP,hQ⟩ := W.maxima θ hθ hc
    let E := actorEquiv e W.A '' D
    refine ⟨E,(Cardinal.mk_image_eq (actorEquiv e W.A).injective).trans hD,?_ ,?_⟩
    · rw [transported_allHits]
      simpa [E,Equiv.preimage_image] using hP
    · rw [transported_infiniteHits]
      simpa [E,Equiv.preimage_image] using hQ
  eventually_ne a b h := by
    let q := actorEquiv e W.A
    obtain ⟨N,hN⟩ := W.eventually_ne (q.symm a) (q.symm b) (fun h' => h (q.symm.injective h'))
    exact ⟨N,fun n hn he => hN n hn (q.injective he)⟩
  finiteCommon := by
    obtain ⟨b,hb⟩ := W.finiteCommon
    refine ⟨actorEquiv e W.A b,?_⟩
    intro F
    refine (hb F).trans (card_preimage_restrict (f := actorEquiv e W.A)
      (actorEquiv e W.A).injective.injOn ?_)
    intro a ha n hn
    simp [transportReduction,ha n hn]

noncomputable def fixedANat : ℕ ≃ ℕ :=
  fixedOuterEquiv.symm.trans (fixedAOuter.trans fixedOuterEquiv)

noncomputable def fixedBNat : ℕ ↪ ℕ :=
  (fixedOuterEquiv.symm.toEmbedding.trans fixedBOuter).trans fixedOuterEquiv.toEmbedding

theorem conjugate_iterate {X Y : Type} (e : X ≃ Y) (f : X → X) (n : ℕ) :
    e ∘ f^[n] ∘ e.symm = (e ∘ f ∘ e.symm)^[n] := by
  funext x
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Function.comp_apply] at ih ⊢
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp only [Function.comp_apply]
    rw [← ih]
    simp

theorem fixed_spectrum_nat_of_allIndexS (h : AllIndexS) :
    ∃ W : SpectrumWitness ℕ,
      (∀ n, W.r.f n = (fixedANat : ℕ→ℕ)^[n] ∘ fixedBNat ∘
        (fixedANat.symm : ℕ→ℕ)^[n]) ∧
      ∀ a ∈ W.A, fixedANat '' a ∈ W.A ∧ fixedANat.symm '' a ∈ W.A := by
  obtain ⟨W,hW,hA⟩ := fixed_spectrum_of_allIndexS h
  let e := fixedOuterEquiv
  refine ⟨W.transport e,?_,?_⟩
  · intro n
    change e ∘ W.r.f n ∘ e.symm = _
    rw [hW]
    change e ∘ (fixedAOuter : Outer→Outer)^[n] ∘ fixedBOuter ∘
      (fixedAOuter.symm : Outer→Outer)^[n] ∘ e.symm = _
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
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := ha
    constructor
    · refine ⟨outerA fixedTargetEquiv 1 '' b,hA 1 b hb,?_⟩
      rw [image_image,image_image]
      congr 1
      funext x
      simp [fixedANat,fixedAOuter,outerAEquiv,e]
    · refine ⟨outerA fixedTargetEquiv (-1) '' b,hA (-1) b hb,?_⟩
      rw [image_image,image_image]
      congr 1
      funext x
      simp [fixedANat,fixedAOuter,outerAEquiv,e]

theorem spectrum_nat_of_allIndexS (h : AllIndexS) : HasSpectrum ℕ := by
  obtain ⟨W,_,_⟩ := fixed_spectrum_nat_of_allIndexS h
  exact ⟨W⟩

end PullbackSpectrumMAD
