/- Adapted from EgoFakeFantasy/PCFAlephOmega4 (1425aaf), Apache-2.0.
   Local imports and extracts; see docs/PCF.md. -/
import InfinitaryCombinatorics.PCF.Profile

/-! Transfer across the fibres of the cofinality profile. -/
namespace InfinitaryCombinatorics.PCF
open PcfProject Cardinal Set
universe u
variable {I : Type u}

theorem fiber_bound {a : I → Cardinal.{u}} (p : I → I)
    (hr : ∀ i, (a i).IsRegular) (hmin : ∀ i, #I < a i)
    (d : ∀ i, Point (a (p i))) :
    ∃ b : Section a, ∀ i, d i < b (p i) := by
  have hBound : ∀ k, ∃ b : Point (a k), ∀ (i : I) (hi : p i = k), (hi ▸ d i) < b := by
    intro k
    let e : {i : I // p i = k} → Point (a k) := fun i => i.2 ▸ d i.1
    obtain ⟨b, hb⟩ := strict_bound (hr k) ((mk_subtype_le _).trans_lt (hmin k)) e
    exact ⟨b, fun i hi => hb ⟨i, hi⟩⟩
  choose b hb using hBound
  exact ⟨b, fun i => hb (p i) i rfl⟩

theorem Exact.scale_of_cofinal_orderMap
    {A B : I → Cardinal.{u}} {J : Ideal I}
    {K : Ideal I} {theta : Cardinal.{u}}
    (hTheta : Cardinal.IsRegular theta)
    {d : (length theta).Level ->
      Section A}
    {f : ClosedSection A}
    (hIncreasing : forall {alpha beta}, (length theta).lt alpha beta ->
      (frame A J).eventuallyPointwiseLt (d alpha) (d beta))
    (hExact : Exact J d f)
    (e : Section B ->
      Section A)
    (hBelow : forall x, Below J (e x) f)
    (hCofinal : forall x, Below J x f ->
      exists y, (frame A J).eventuallyLe x (e y))
    (hReflectLe : forall x y, (frame A J).eventuallyLe (e x) (e y) ->
      (frame B K).eventuallyLe x y)
    (hReflectLt : forall x y, (frame A J).eventuallyPointwiseLt (e x) (e y) ->
      (frame B K).eventuallyPointwiseLt x y) :
    Nonempty (PointwiseStrictScale (frame B K)
      (length theta)) := by
  classical
  choose c hc using fun alpha => hCofinal (d alpha) (hExact.1 alpha)
  have hDirected : (frame B K).PointwiseStrictDirectedBelow theta := by
    intro T hT x
    choose stage hStage using fun i : T => hExact.2 (e (x i)) (hBelow (x i))
    obtain ⟨beta, hBeta⟩ := strict_bound hTheta hT stage
    refine ⟨c beta, ?_⟩
    intro i
    apply hReflectLt
    have hStrict := (frame A J).eventuallyLe_eventuallyPointwiseLt_trans
      (hStage i) (hIncreasing (hBeta i))
    exact J.eventually_mono (J.eventually_and hStrict (hc beta)) (by
      intro k hk
      exact ⟨le_trans hk.1.1 hk.2, fun hReverse =>
        hk.1.2 (le_trans hk.2 hReverse)⟩)
  obtain ⟨s⟩ := pointwiseStrictDominatingSequence_of_directedBelow hTheta hDirected c
  refine ⟨⟨s.seq, s.increasing, ?_⟩⟩
  intro x
  obtain ⟨alpha, hAlpha⟩ := hExact.2 (e x) (hBelow x)
  have hle := hReflectLe x (c alpha) ((frame A J).eventuallyLe_trans hAlpha (hc alpha))
  exact ⟨alpha, (frame B K).eventuallyLe_trans hle
    (K.eventually_mono (s.dominates alpha) fun _ hi => hi.1)⟩

variable {a : I → Cardinal.{u}} {θ : Cardinal.{u}} {J : Ideal I}
    {d : Point θ → Section a} {f : ClosedSection a}

/-- A profile may identify several coordinates. Rounding independently
then bounding over each fibre makes a single section on the target. -/
theorem Exact.transfer (hf : Exact J d f) (hθ : θ.IsRegular)
    (inc : ∀ {α β}, α < β → (frame a J).eventuallyPointwiseLt (d α) (d β))
    (p : I → I) (hr : ∀ i, (a i).IsRegular) (hmin : ∀ i, #I < a i)
    (hp : J.Eventually fun i => a (p i) = profile f i) :
    Nonempty (PointwiseStrictScale (frame a (J.pushforward p)) (length θ)) := by
  classical
  let G := fun i => a (p i) = profile f i
  choose q hm hc using fun i (hi : G i) => fundamental (T := Cut f i) hi
  let α₀ : Point θ := Ordinal.ToType.mk ⟨0, hθ.ord_pos⟩
  let e : Section a → Section a := fun x i =>
    if hi : G i then (q i hi (x (p i))).val else d α₀ i
  have he (x : Section a) (i) (hi : G i) : e x i = (q i hi (x (p i))).val :=
    dif_pos hi
  apply hf.scale_of_cofinal_orderMap hθ inc e
  · intro x
    refine J.eventually_mono hp fun i hi => ?_
    simpa only [he x i hi] using (q i hi (x (p i))).property
  · intro x hx
    have hround (i) : ∃ t : Point (a (p i)), ∀ hi : G i, ↑(x i) < f i →
        x i ≤ (q i hi t).val := by
      by_cases h : G i ∧ ↑(x i) < f i
      · obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hc i h.1 ⟨x i, h.2⟩
        exact ⟨t, fun _ _ => ht⟩
      · exact ⟨d α₀ (p i), fun hi hb => (h ⟨hi, hb⟩).elim⟩
    choose r hrnd using hround
    obtain ⟨b, hb⟩ := fiber_bound p hr hmin r
    refine ⟨b, J.eventually_mono (J.eventually_and hp hx) fun i hi => ?_⟩
    change x i ≤ e b i
    rw [he b i hi.1]
    exact (hrnd i hi.1 hi.2).trans ((hm i hi.1).monotone (hb i).le)
  · intro x y hxy
    refine J.eventually_mono (J.eventually_and hp hxy) fun i hi => ?_
    have ht : e x i ≤ e y i := hi.2
    have hgi : G i := hi.1
    rw [he x i hgi, he y i hgi] at ht
    exact (hm i hi.1).le_iff_le.mp ht
  · intro x y hxy
    refine J.eventually_mono (J.eventually_and hp hxy) fun i hi => ?_
    have ht : e x i < e y i := lt_of_not_ge hi.2.2
    have hgi : G i := hi.1
    rw [he x i hgi, he y i hgi] at ht
    have hlt := (hm i hi.1).lt_iff_lt.mp ht
    exact ⟨hlt.le, hlt.not_ge⟩

end InfinitaryCombinatorics.PCF
