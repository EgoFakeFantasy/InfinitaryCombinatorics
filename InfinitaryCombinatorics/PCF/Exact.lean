/- Adapted from EgoFakeFantasy/PCFAlephOmega4 (1425aaf), Apache-2.0.
   Local imports and extracts; see docs/PCF.md. -/
import InfinitaryCombinatorics.PCF.Threshold
import Mathlib.Data.W.Cardinal

/-! Exact upper bounds. A code denotes an entire closed section. A node
reads the diagonal of its children, then chooses a single counterexample
for this diagonal. No recursion into a universe of ordinals is needed. -/
namespace InfinitaryCombinatorics.PCF
open PcfProject Cardinal Set
universe u

abbrev ClosedSection {I : Type u} (a : I → Cardinal.{u}) :=
  (i : I) → WithTop (Point (a i))

variable {I : Type u} {a : I → Cardinal.{u}} {θ : Cardinal.{u}}

def Below (J : Ideal I) (x : Section a) (f : ClosedSection a) : Prop :=
  J.Eventually fun i => (x i : WithTop (Point (a i))) < f i

def Exact (J : Ideal I) (d : Point θ → Section a) (f : ClosedSection a) : Prop :=
  (∀ α, Below J (d α) f) ∧
    ∀ x, Below J x f → ∃ α, (frame a J).eventuallyLe x (d α)

namespace Hull
abbrev HullLabel
    (I : Type u) : Type u := I ⊕ I

def hullArity
    (I : Type u) :
    HullLabel I -> Type u
  | Sum.inl _ => PEmpty
  | Sum.inr _ => I

abbrev HullCode
    (I : Type u) : Type u :=
  WType (hullArity I)

def hullTopCode
    {I : Type u} (i : I) :
    HullCode I :=
  WType.mk (Sum.inl i) (fun z => nomatch z)

def hullWitnessCode
    {I : Type u}
    (i : I)
    (children : I -> HullCode I) :
    HullCode I :=
  WType.mk (Sum.inr i) children

theorem mk_hullCode_le_two_power
    {I : Type u}
    (hIndexInfinite : Cardinal.aleph0 <= Cardinal.mk I) :
    Cardinal.mk (HullCode I) <=
      (2 : Cardinal.{u}) ^ Cardinal.mk I := by
  let kappa : Cardinal.{u} := Cardinal.mk I
  let mu : Cardinal.{u} := 2 ^ kappa
  have hKappaNe : kappa ≠ 0 := by
    exact ne_of_gt (Cardinal.aleph0_pos.trans_le hIndexInfinite)
  have hKappaMu : kappa <= mu := (Cardinal.cantor kappa).le
  have hMuInfinite : Cardinal.aleph0 <= mu :=
    hIndexInfinite.trans hKappaMu
  have hMuNe : mu ≠ 0 := ne_of_gt
    (Cardinal.aleph0_pos.trans_le hMuInfinite)
  have hMuPower : mu ^ kappa = mu := by
    dsimp only [mu]
    rw [← Cardinal.power_mul,
      Cardinal.mul_eq_left hIndexInfinite le_rfl hKappaNe]
  have hLabelLe : Cardinal.mk (HullLabel I) <=
      mu := by
    change Cardinal.mk (I ⊕ I) <= mu
    rw [Cardinal.mk_sum]
    rw [Cardinal.lift_id (Cardinal.mk I)]
    rw [Cardinal.add_eq_left hIndexInfinite le_rfl]
    exact hKappaMu
  have hArityPower : forall label : HullLabel I,
      mu ^ Cardinal.mk (hullArity I label) <= mu := by
    intro label
    rcases label with i | i
    · simp only [hullArity, Cardinal.mk_pempty]
      simpa using Cardinal.one_le_iff_ne_zero.mpr hMuNe
    · change mu ^ kappa <= mu
      rw [hMuPower]
  apply WType.cardinalMk_le_of_le
  calc
    (Cardinal.sum fun label : HullLabel I =>
        mu ^ Cardinal.mk (hullArity I label)) <=
        Cardinal.mk (HullLabel I) *
          ⨆ label : HullLabel I,
            mu ^ Cardinal.mk
              (hullArity I label) :=
      Cardinal.sum_le_mk_mul_iSup _
    _ <= mu * mu := mul_le_mul' hLabelLe (ciSup_le' hArityPower)
    _ = mu := Cardinal.mul_eq_left hMuInfinite le_rfl hMuNe

theorem mk_hullColorCode_le_two_power
    {I : Type u}
    (hIndexInfinite : Cardinal.aleph0 <= Cardinal.mk I) :
    Cardinal.mk (I -> HullCode I) <=
      (2 : Cardinal.{u}) ^ Cardinal.mk I := by
  rw [Cardinal.mk_arrow]
  simp only [Cardinal.lift_id]
  have hHull :=
    mk_hullCode_le_two_power hIndexInfinite
  have hKappaNe : Cardinal.mk I ≠ 0 := by
    exact ne_of_gt (Cardinal.aleph0_pos.trans_le hIndexInfinite)
  calc
    Cardinal.mk (HullCode I) ^ Cardinal.mk I <=
      ((2 : Cardinal.{u}) ^ Cardinal.mk I) ^ Cardinal.mk I :=
      Cardinal.power_le_power_right hHull
    _ = (2 : Cardinal.{u}) ^ Cardinal.mk I := by
      rw [← Cardinal.power_mul,
        Cardinal.mul_eq_left hIndexInfinite le_rfl hKappaNe]

variable (J : Ideal I) (d : Point θ → Section a) (x₀ : Section a)

def Bad (f : ClosedSection a) (x : Section a) : Prop :=
  Below J x f ∧ ¬ ∃ α, (frame a J).eventuallyLe x (d α)

noncomputable def counter (f : ClosedSection a) : Section a := by
  classical
  exact if h : ∃ x, Bad J d f x then Classical.choose h else x₀

noncomputable def algebra :
    (Σ t, hullArity I t → ClosedSection a) → ClosedSection a
  | ⟨.inl _, _⟩ => fun _ => ⊤
  | ⟨.inr _, v⟩ => fun i => ↑(counter J d x₀ (fun j => v j j) i)

noncomputable def eval : HullCode I → ClosedSection a :=
  WType.elim _ (algebra J d x₀)

theorem least (i₀ : I) (α : Point θ) (i : I) :
    ∃ c, ↑(d α i) < eval J d x₀ c i ∧
      ∀ z, ↑(d α i) < eval J d x₀ z i → eval J d x₀ c i ≤ eval J d x₀ z i := by
  let S : Set (WithTop (Point (a i))) :=
    {y | ∃ z, eval J d x₀ z i = y ∧ ↑(d α i) < y}
  have hs : S.Nonempty := ⟨⊤, hullTopCode i₀, rfl, WithTop.coe_lt_top _⟩
  obtain ⟨y, ⟨c, rfl, hc⟩, hm⟩ := wellFounded_lt.has_min S hs
  exact ⟨c, hc, fun z hz => le_of_not_gt (hm _ ⟨z, rfl, hz⟩)⟩

end Hull
open Hull

theorem cofinal_color {β : Type u} (hr : θ.IsRegular) (hs : #β < θ)
    (color : Point θ → β) : ∃ c, ∀ α, ∃ γ, α ≤ γ ∧ color γ = c := by
  by_contra! hn
  choose b hb using hn
  obtain ⟨γ, hγ⟩ := strict_bound hr hs b
  exact hb (color γ) γ (hγ _).le rfl

/-- Exactness in the product with a top adjoined at each coordinate. -/
theorem exact_bound [Infinite I] {J : Ideal I} (hr : θ.IsRegular) (hp : 2 ^ #I < θ)
    (d : Point θ → Section a)
    (inc : ∀ {α β}, α < β → (frame a J).eventuallyPointwiseLt (d α) (d β)) :
    ∃ f, Exact J d f := by
  classical
  let i₀ := Classical.choice (inferInstance : Nonempty I)
  let α₀ : Point θ := Ordinal.ToType.mk ⟨0, hr.ord_pos⟩
  let x₀ := d α₀
  choose color ht hm using least J d x₀ i₀
  obtain ⟨c, hc⟩ := cofinal_color hr
    ((mk_hullColorCode_le_two_power (aleph0_le_mk I)).trans_lt hp) color
  let f : ClosedSection a := fun i => eval J d x₀ (c i) i
  refine ⟨f, fun α => ?_, fun x hx => ?_⟩
  · obtain ⟨β, hβ, rfl⟩ := hc α
    have hle : (frame a J).eventuallyLe (d α) (d β) := by
      rcases hβ.eq_or_lt with rfl | hlt
      · exact (frame a J).eventuallyLe_refl _
      · exact J.eventually_mono (inc hlt) fun _ h => h.1
    exact J.eventually_mono hle fun i hi =>
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr hi) (ht β i)
  · by_contra hn
    have bad : ∃ y, Bad J d f y := ⟨x, hx, hn⟩
    let w := counter J d x₀ f
    have hw : Bad J d f w := by
      unfold w counter
      rw [dif_pos bad]
      exact Classical.choose_spec bad
    obtain ⟨β, _, he⟩ := hc α₀
    refine hw.2 ⟨β, J.eventually_mono hw.1 fun i hi => le_of_not_gt fun hlt => ?_⟩
    have hmin := hm β i (hullWitnessCode i₀ c) (WithTop.coe_lt_coe.mpr hlt)
    rw [he] at hmin
    exact hi.not_ge hmin

end InfinitaryCombinatorics.PCF
