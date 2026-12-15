import InfinitaryCombinatorics.PCF.NormalSpectrum
import InfinitaryCombinatorics.PCF.GammaProduct

/-!
# Diagonal cofinality for an arbitrary family of enumerations

Eisworth, *Covering numbers and pcf theory*, Lemmas 4.5 and 4.7.
Work with a set of test maps instead of duplicating the arguments
for one sequence and for all sequences. Maps may repeat coordinates.
-/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I D : Type u} {a : I → Cardinal.{u}} {κ M τ : Cardinal.{u}}
  {b : Point κ → Cardinal.{u}} {P : Set (Point κ → I)}

theorem DiagonalCofinal.lower {d : D → Section b}
    (h : DiagonalCofinal b d) (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (ht : NormalPossible b τ) : τ ≤ #D := by
  obtain ⟨hτ,J,hj,hn,ht⟩ := ht
  by_contra! hlt
  obtain ⟨s⟩ := ht.hasScaleWitness
  choose p hp using fun x : D => s.cofinal (d x)
  obtain ⟨t,ht'⟩ := strict_bound hτ hlt p
  obtain ⟨x,hx⟩ := (diagonalCofinal_iff_normal hk hu).mp h J hj hn (s.seq t)
  exact hx ((frame b J).eventuallyLe_trans (hp x) (s.eventuallyLe_of_lt (ht' x)))

/-- A supporting ultrafilter with a true cofinality already realized
by a proper normal localization. The ultrafilter is not claimed normal. -/
theorem normalWitness (hr : ∀ i, (b i).IsRegular) (hp : ∀ i, κ < b i)
    {J : Ideal (Point κ)} (hj : J.IsProper) (hn : IsNormalIdeal J) :
    ∃ τ, NormalPossible b τ ∧ ∃ U : Ideal (Point κ), U.IsUltrafilterDual ∧ Ideal.Le J U ∧
      HasTrueCofinality (frame b U) (length τ) := by
  obtain ⟨T,ν,_,ht,hν,_,⟨s⟩⟩ := local_pcf hr (fun i => (mk_ord_toType _).trans_lt (hp i))
    (S := univ) (J := J) hj
  have ht' := (J.localize_isProper_iff (· ∈ T)).mpr ht
  obtain ⟨U,hU,hl⟩ := exists_ultrafilterDual_ideal_extending _ ht'
  exact ⟨ν,⟨hν,_,ht',hn.localize T,tcf_of_scale b hν (s.toScale ht')⟩,
    U,hU,Ideal.le_trans (J.le_localize _) hl,tcf_of_scale b hν
      ((s.withLargerIdeal _ hl).toScale hU.isProper)⟩

/-- Bound a section on the repeated-coordinate product by a
single section on its original labels. -/
theorem section_above_map {X : Type u} (hr : ∀ i, (a i).IsRegular)
    (p : X → I) (hf : ∀ i, #{x // p x = i} < a i)
    (g : Section (a ∘ p)) : ∃ f : Section a, ∀ x, g x < f (p x) := by
  have bound (i : I) : ∃ z : Point (a i), ∀ x (e : p x = i), (e ▸ g x) < z := by
    let f : {x // p x = i} → Point (a i) := fun x => x.property ▸ g x.val
    obtain ⟨z,hz⟩ := strict_bound (hr i) (hf i) f
    exact ⟨z,fun x e => hz ⟨x,e⟩⟩
  choose f hf using bound
  exact ⟨f,fun x => hf _ x rfl⟩

def NormalCofinalOn (a : I → Cardinal.{u}) (P : Set (Point κ → I))
    (D : Set (Section a)) : Prop :=
  ∀ p ∈ P, DiagonalCofinal (a ∘ p) (fun d : D => fun i => d.val (p i))

def NormalSpectrumOn (a : I → Cardinal.{u}) (P : Set (Point κ → I)) : Set Cardinal.{u} :=
  {τ | ∃ p ∈ P, NormalPossible (a ∘ p) τ}

/-- A single family works simultaneously for every test map, not
one family per map. Both forms of progressivity are explicit. -/
theorem normalCofinalOn_iff (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) (hi : ∀ i, #I < a i) :
    (∃ D : Set (Section a), #D ≤ M ∧ NormalCofinalOn a P D) ↔
      ∀ τ ∈ NormalSpectrumOn a P, τ ≤ M := by
  constructor
  · rintro ⟨D,hD,hd⟩ τ ⟨p,hp,ht⟩
    exact ((hd p hp).lower hk hu ht).trans hD
  intro hb
  by_cases h : P.Nonempty
  · obtain ⟨p,hp'⟩ := h
    obtain ⟨ν,hν,_⟩ := normalWitness (b := a ∘ p) (fun i => hr _) (fun i => hp _)
      (pointNS_proper hk hu) (pointNS_normal hk hu)
    have hm := hν.1.aleph0_le.trans (hb _ ⟨p,hp',hν⟩)
    obtain ⟨D,hD,hco⟩ := bounded_universal hr hi hm
    refine ⟨D,hD,fun q hq => (diagonalCofinal_iff_normal hk hu).mpr ?_⟩
    intro J hj hn g
    obtain ⟨τ,hτ,U,hU,hle,ht⟩ := normalWitness (b := a ∘ q)
      (fun i => hr _) (fun i => hp _) hj hn
    have hf (i) : #{x // q x = i} < a i :=
      (mk_subtype_le _).trans_lt ((mk_ord_toType _).trans_lt (hp i))
    have hq' := tcf_pushforward_of_small_fibres q (fun _ => rfl) hr hf hU.isProper hτ.1 ht
    obtain ⟨f,hf'⟩ := section_above_map hr q hf g
    obtain ⟨d,hd⟩ := hco _ (hU.pushforward q) τ (hb τ ⟨q,hq,hτ⟩) hq' f
    refine ⟨d,fun h => hU.isProper ?_⟩
    have he : U.Eventually (fun i => f (q i) ≤ d.val (q i)) := hd
    exact U.subset_small (U.union_small he (hle _ h))
      fun i _ => or_iff_not_imp_left.mpr fun h' hd' => (hf' i).not_ge ((not_not.mp h').trans hd')
  · exact ⟨∅,by simp,fun p hp => (h ⟨p,hp⟩).elim⟩

/-- A concrete comparison family even on a nonprogressive
ambient product. Only the fibres of the test maps must be small. -/
theorem normalCofinalOn_univ (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) :
    NormalCofinalOn a P univ := by
  intro p _
  apply (diagonalCofinal_iff_normal hk hu).mpr
  intro J hj _ g
  obtain ⟨f,hf⟩ := section_above_map hr p
    (fun i => (mk_subtype_le _).trans_lt ((mk_ord_toType _).trans_lt (hp i))) g
  exact ⟨⟨f,mem_univ _⟩,fun h => hj (J.subset_small h fun i _ => (hf i).not_ge)⟩

noncomputable def normalCofinalityOn (a : I → Cardinal.{u}) (P : Set (Point κ → I)) :
    Cardinal.{u} := sInf {M | ∃ D : Set (Section a), #D ≤ M ∧ NormalCofinalOn a P D}

theorem normalCofinalityOn_spec (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) (P : Set (Point κ → I)) :
    IsLeast {M | ∃ D : Set (Section a), #D ≤ M ∧ NormalCofinalOn a P D}
      (normalCofinalityOn a P) := by
  let S := {M | ∃ D : Set (Section a), #D ≤ M ∧ NormalCofinalOn a P D}
  have h : #(Section a) ∈ S := ⟨univ,mk_univ.le,normalCofinalOn_univ hk hu hr hp⟩
  obtain ⟨M,hM,hmin⟩ := Cardinal.lt_wf.has_min S ⟨_,h⟩
  have he : IsLeast S M := ⟨hM,fun _ h' => le_of_not_gt (hmin _ h')⟩
  exact (show normalCofinalityOn a P = M from he.csInf_eq).symm ▸ he

/-- Lemma 4.7 takes all test maps and #I ≤ κ. Here any set of tests
is allowed, including no tests, and only progressivity is needed. -/
theorem normalCofinalityOn_eq (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hr : ∀ i, (a i).IsRegular) (hp : ∀ i, κ < a i) (hi : ∀ i, #I < a i)
    (P : Set (Point κ → I)) :
    normalCofinalityOn a P = sSup (NormalSpectrumOn a P) := by
  have he := normalCofinalityOn_spec hk hu hr hp P
  have h := (normalCofinalOn_iff hk hu hr hp hi).mp he.1
  exact le_antisymm (he.2 ((normalCofinalOn_iff hk hu hr hp hi).mpr
    (fun _ ht => le_csSup ⟨_,h⟩ ht))) (csSup_le' h)

/-- Lemma 4.5 is the singleton-test instance of the simultaneous theorem. -/
theorem diagonalCofinality_eq (hk : κ.IsRegular) (hu : ℵ₀ < κ)
    (hr : ∀ i, (b i).IsRegular) (hp : ∀ i, κ < b i) :
    IsLeast {M | ∃ D : Set (Section b), #D ≤ M ∧ DiagonalCofinal b (fun d : D => d.val)}
      (sSup {τ | NormalPossible b τ}) := by
  let P : Set (Point κ → Point κ) := {id}
  have he := normalCofinalityOn_spec hk hu hr hp P
  have h := normalCofinalityOn_eq hk hu hr hp
    (fun i => (mk_ord_toType _).trans_lt (hp i)) P
  have eq : NormalSpectrumOn b P = {τ | NormalPossible b τ} := by
    ext τ
    constructor
    · rintro ⟨p,hp,h⟩
      obtain rfl : p = id := hp
      exact h
    · exact fun ht => ⟨id,rfl,ht⟩
  rw [h,eq] at he
  obtain ⟨D,hD,hd⟩ := he.1
  refine ⟨⟨D,hD,hd id rfl⟩,?_⟩
  rintro M ⟨D,hD,hd⟩
  apply he.2
  refine ⟨D,hD,?_⟩
  intro p hp
  obtain rfl : p = id := hp
  exact hd

end InfinitaryCombinatorics.PCF
