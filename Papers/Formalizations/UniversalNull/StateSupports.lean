import Formalizations.UniversalNull.SamplerState
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Order.Hom.CompleteLattice

/-! The Boolean support calculation common to the two quotient arguments.
The first mixture supplies possible positivity. The second takes the orbit
of the resulting event in the target algebra. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState

variable {A B U : Type*} [BooleanAlgebra A] [CompleteBooleanAlgebra B] [BooleanAlgebra U]
    {I G : Type*}

theorem support_projection
    (i : BoundedLatticeHom U A) (j : BoundedLatticeHom U B)
    (pa : A → U) (pb : B → U)
    (ha : ∀ x r, pa x ≤ r ↔ x ≤ i r) (hb : ∀ y r, pb y ≤ r ↔ y ≤ j r)
    (e : A → B) (zero : ∀ x, e x = ⊥ ↔ x = ⊥)
    (cut : ∀ x r, e (x ⊓ i r) = e x ⊓ j r) (x : A) :
    pb (e x) = pa x := by
  have eq (r) : pb (e x) ≤ r ↔ pa x ≤ r := by
    rw [hb,ha,← compl_compl (j r),← compl_compl (i r),
      le_compl_iff_disjoint_right,le_compl_iff_disjoint_right,
      disjoint_iff,disjoint_iff,← map_compl',← map_compl',← cut,zero]
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem mix_support (i : BoundedLatticeHom U A) (j : BoundedLatticeHom U B)
    (states : I → BoundedLatticeHom A B) (agree : ∀ k r, states k (i r) = j r)
    (hit : ∀ x : A, x ≠ ⊥ → ∃ k, states k x ≠ ⊥)
    (pa : A → U) (pb : B → U)
    (ha : ∀ x r, pa x ≤ r ↔ x ≤ i r) (hb : ∀ y r, pb y ≤ r ↔ y ≤ j r)
    (x : A) : pb (⨆ k, states k x) = pa x := by
  apply support_projection i j pa pb ha hb (fun z => ⨆ k, states k z) _ _ x
  · intro z
    constructor
    · intro h
      by_contra ne
      obtain ⟨k,hk⟩ := hit z ne
      exact hk (bot_unique ((le_iSup (fun k => states k z) k).trans h.le))
    rintro rfl
    simp
  intro z r
  simp_rw [map_inf,agree,iSup_inf_eq]

variable [Group G]

theorem orbit_projection (j : BoundedLatticeHom U B) (pb : B → U)
    (hb : ∀ y r, pb y ≤ r ↔ y ≤ j r) (act : G → B ≃o B)
    (one : ∀ y, act 1 y = y) (mul : ∀ g h y, act g (act h y) = act (g*h) y)
    (fix : ∀ g r, act g (j r) = j r)
    (full : ∀ y, (∀ g, act g y = y) → ∃ r, y = j r)
    (y : B) : (⨆ g, act g y) = j (pb y) := by
  have closed (g : G) : act g (⨆ h, act h y) = ⨆ h, act h y := by
    rw [(act g).map_iSup]
    simp_rw [mul]
    exact (Equiv.mulLeft g).surjective.iSup_comp (fun h => act h y)
  obtain ⟨r,eq⟩ := full _ closed
  apply le_antisymm
  · apply iSup_le
    intro g
    have h := (act g).monotone ((hb y (pb y)).mp le_rfl)
    rwa [fix] at h
  rw [eq]
  have le : y ≤ j r := (one y).ge.trans ((le_iSup (fun g => act g y) 1).trans eq.le)
  have p := (hb y r).mpr le
  exact inf_eq_left.mp (by rw [← map_inf,inf_eq_left.mpr p])

omit [Group G] in
/-- Reverse reading. One extension of both columns is chosen first,
then the translating element may depend on the positive event. -/
theorem reverse_positive {Y T : Type*} [BooleanAlgebra Y] [BooleanAlgebra T]
    (f : BoundedLatticeHom Y A) (k : BoundedLatticeHom T A)
    (u : BoundedLatticeHom Y B) (j : BoundedLatticeHom T B)
    (ind : ∀ q t, f q ⊓ k t = ⊥ → q = ⊥ ∨ t = ⊥)
    (dense : ∀ x : A, x ≠ ⊥ → ∃ q t, q ≠ ⊥ ∧ t ≠ ⊥ ∧ f q ⊓ k t ≤ x)
    (faithful : Function.Injective j) (act : G → A ≃o A) (move : G → Y ≃o Y)
    (left : ∀ g q, act g (f q) = f (move g q))
    (right : ∀ g t, act g (k t) = k t)
    (saturate : ∀ q, q ≠ ⊥ → (⨆ g, u (move g q)) = ⊤) :
    ∃ s : BoundedLatticeHom A B, (∀ q, s (f q) = u q) ∧ (∀ t, s (k t) = j t) ∧
      ∀ x, x ≠ ⊥ → ∃ g, s (act g x) ≠ ⊥ := by
  obtain ⟨s,sf,sk⟩ := two_columns f k u j (fun q t e => by
    rcases ind q t e with h|h <;> simp [h])
  refine ⟨s,sf,sk,?_⟩
  intro x hx
  obtain ⟨q,t,hq,ht,le⟩ := dense x hx
  by_contra! all
  have z (g) : u (move g q) ⊓ j t = ⊥ := by
    have l := (act g).monotone le
    rw [(act g).map_inf,left,right] at l
    have l' : s (f (move g q) ⊓ k t) ≤ s (act g x) :=
      inf_eq_left.mp (by rw [← map_inf,inf_eq_left.mpr l])
    rw [map_inf,sf,sk,all] at l'
    exact bot_unique l'
  have zero : j t = ⊥ := by
    calc
      _ = (⨆ g, u (move g q)) ⊓ j t := by rw [saturate q hq,top_inf_eq]
      _ = ⊥ := by rw [iSup_inf_eq]; simp [z]
  exact ht (faithful (zero.trans (map_bot j).symm))

/-- Positivity support after both mixtures, for the same reverse state
on the two columns. The second action is on the values of the name. -/
theorem reverse_support {Y : Type*} [BooleanAlgebra Y]
    (f : BoundedLatticeHom Y A) (k : BoundedLatticeHom U A)
    (u : BoundedLatticeHom Y B) (j : BoundedLatticeHom U B)
    (ind : ∀ q t, f q ⊓ k t = ⊥ → q = ⊥ ∨ t = ⊥)
    (dense : ∀ x : A, x ≠ ⊥ → ∃ q t, q ≠ ⊥ ∧ t ≠ ⊥ ∧ f q ⊓ k t ≤ x)
    (faithful : Function.Injective j) (act : G → A ≃o A) (move : G → Y ≃o Y)
    (left : ∀ g q, act g (f q) = f (move g q))
    (right : ∀ g t, act g (k t) = k t)
    (saturate : ∀ q, q ≠ ⊥ → (⨆ g, u (move g q)) = ⊤)
    (pa : A → U) (pb : B → U)
    (ha : ∀ x r, pa x ≤ r ↔ x ≤ k r) (hb : ∀ y r, pb y ≤ r ↔ y ≤ j r)
    (β : G → B ≃o B)
    (one : ∀ y, β 1 y = y) (mul : ∀ g h y, β g (β h y) = β (g*h) y)
    (fix : ∀ g r, β g (j r) = j r)
    (full : ∀ y, (∀ g, β g y = y) → ∃ r, y = j r) :
    ∃ s : BoundedLatticeHom A B, (∀ q, s (f q) = u q) ∧ (∀ t, s (k t) = j t) ∧
      ∀ x, (⨆ h, β h (⨆ g, s (act g x))) = j (pa x) := by
  obtain ⟨s,sf,sk,hit⟩ := reverse_positive f k u j ind dense faithful act move left right saturate
  refine ⟨s,sf,sk,fun x => ?_⟩
  let states : G → BoundedLatticeHom A B := fun g => s.comp (.ofClass (act g))
  have eq (g r) : states g (k r) = j r := by
    change s (act g (k r)) = j r
    rw [right,sk]
  exact (orbit_projection j pb hb β one mul fix full _).trans
    (congrArg j (mix_support k j states eq hit pa pb ha hb x))

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
