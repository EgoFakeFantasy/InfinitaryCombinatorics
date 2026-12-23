import Formalizations.UniversalNull.ChargeIntegral

/-! Extend an arbitrary finitely additive charge over a common product.
Only finite intersections in the chosen right point are used. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
open Filter
open scoped ENNReal Topology

variable {A B W U : Type*} [BooleanAlgebra A] [BooleanAlgebra B] [BooleanAlgebra W]
    [BooleanAlgebra U] {p : A → ℝ≥0∞}

theorem Charge.full_cut (hp : Charge p) {d : A} (one : p d = 1) (b : A) :
    p (b ⊓ d) = p b := by
  have no : p dᶜ = 0 := by
    apply (ENNReal.add_right_inj (show p d ≠ ∞ by simp [one])).mp
    rw [← hp.2.2 _ _ inf_compl_eq_bot,sup_compl_eq_top,hp.2.1,one,add_zero]
  have z : p (b ⊓ dᶜ) = 0 := bot_unique ((hp.mono inf_le_right).trans_eq no)
  have e := hp.2.2 (b ⊓ d) (b ⊓ dᶜ)
    (disjoint_iff.mp (disjoint_compl_right.mono inf_le_right inf_le_right))
  rw [sup_inf_inf_compl,z,add_zero] at e
  exact e.symm

theorem Charge.over_one (hp : Charge p) (i : BoundedLatticeHom A B) (d : B)
    (kill : ∀ a, i a ⊓ d = ⊥ → p a = 0) :
    ∃ q : B → ℝ≥0∞, Charge q ∧ (∀ a, q (i a) = p a) ∧ q d = 1 := by
  have mono : Monotone i := fun _ _ h =>
    inf_eq_left.mp (by rw [← InfHomClass.map_inf,inf_eq_left.mpr h])
  obtain ⟨q,hq,eq⟩ := hp.descend (fun a => i a ⊓ d)
    (fun _ _ le => inf_le_inf (mono le) le_rfl) (fun a b h =>
      Disjoint.mono inf_le_left inf_le_left (disjoint_iff.mpr
        (by rw [← InfHomClass.map_inf,disjoint_iff.mp h]; exact map_bot i))) kill
  have one : q d = 1 := by simpa [hp.2.1] using eq ⊤
  exact ⟨q,hq,fun a => (hq.full_cut one _).symm.trans (eq a),one⟩

open Classical in
theorem Charge.over_filter (hp : Charge p) (i : BoundedLatticeHom A B)
    (k : BoundedLatticeHom W B) (x : Point W)
    (kill : ∀ t, x t → ∀ a, i a ⊓ k t = ⊥ → p a = 0) :
    ∃ q : B → ℝ≥0∞, Charge q ∧ (∀ a, q (i a) = p a) ∧
      ∀ a t, q (i a ⊓ k t) = if x t then p a else 0 := by
  classical
  let I := {t : W // x t}
  letI : Nonempty I := ⟨⟨⊤,by simp⟩⟩
  letI : IsCodirectedOrder I := ⟨fun t u =>
    ⟨⟨t.val ⊓ u.val,by rw [InfHomClass.map_inf]; exact ⟨t.property,u.property⟩⟩,
      inf_le_left,inf_le_right⟩⟩
  choose v hv old one using fun t : I => hp.over_one i (k t.val) (kill _ t.property)
  let F := Ultrafilter.of (atBot : Filter I)
  let q (a : B) := (F.map fun t => v t a).lim
  have conv (a) : Tendsto (fun t => v t a) (F : Filter I) (𝓝 (q a)) := Ultrafilter.le_nhds_lim _
  have hq : Charge q := by
    refine ⟨tendsto_nhds_unique (conv _) (tendsto_const_nhds.congr fun t => (hv t).1.symm),
      tendsto_nhds_unique (conv _) (tendsto_const_nhds.congr fun t => (hv t).2.1.symm),?_⟩
    exact fun a b d => tendsto_nhds_unique (conv _)
      (((conv a).add (conv b)).congr fun t => ((hv t).2.2 _ _ d).symm)
  have eq (a) : q (i a) = p a :=
    tendsto_nhds_unique (conv _) (tendsto_const_nhds.congr fun t => (old t a).symm)
  have yes (t : W) (h : x t) : q (k t) = 1 := by
    apply tendsto_nhds_unique (conv _)
    apply tendsto_const_nhds.congr'
    filter_upwards [show ∀ᶠ u in (F : Filter I), u ≤ (⟨t,h⟩ : I) from
      Ultrafilter.of_le _ (eventually_le_atBot _)] with u le
    have l : k u.val ≤ k t := inf_eq_left.mp (by
      rw [← InfHomClass.map_inf,inf_eq_left.mpr (show u.val ≤ t from le)])
    exact le_antisymm ((one u).ge.trans ((hv u).mono l))
      (((hv u).mono le_top).trans_eq (hv u).2.1)
  refine ⟨q,hq,eq,fun a t => ?_⟩
  split
  · rename_i h
    exact (hq.full_cut (yes t h) _).trans (eq a)
  rename_i h
  have ht := yes tᶜ (by rw [map_compl']; exact h)
  rw [map_compl'] at ht
  rw [← hq.full_cut ht,inf_assoc,inf_compl_eq_bot,inf_bot_eq,hq.1]

open Classical in
theorem Charge.common_product (hp : Charge p) (i : BoundedLatticeHom A B)
    (k : BoundedLatticeHom W B) (x : Point W)
    (f : BoundedLatticeHom U A) (g : BoundedLatticeHom U W)
    (π : W → U) (adj : GaloisConnection π g)
    (rect : ∀ a t, i a ⊓ k t = ⊥ → a ⊓ f (π t) = ⊥)
    (truth : ∀ u, x (g u) → p (f u) = 1) :
    ∃ q : B → ℝ≥0∞, Charge q ∧ (∀ a, q (i a) = p a) ∧
      ∀ a t, q (i a ⊓ k t) = if x t then p a else 0 := by
  apply hp.over_filter i k x
  intro t ht a e
  have le : x t ≤ x (g (π t)) :=
    inf_eq_left.mp (by rw [← InfHomClass.map_inf,inf_eq_left.mpr (adj.le_u_l t)])
  rw [← hp.full_cut (truth _ (le ht)),rect a t e,hp.1]

theorem Charge.valuation (hp : Charge p) (a b : A) :
    (p (a ⊔ b)).toReal + (p (a ⊓ b)).toReal = (p a).toReal + (p b).toReal := by
  have fin (d : A) : p d ≠ ∞ :=
    ((hp.mono (le_top (a := d))).trans_lt (by rw [hp.2.1]; exact ENNReal.one_lt_top)).ne
  have a1 := hp.2.2 a (b ⊓ aᶜ)
    (disjoint_iff.mp (disjoint_compl_right.mono_right inf_le_right))
  have b1 := hp.2.2 (b ⊓ a) (b ⊓ aᶜ)
    (disjoint_iff.mp (disjoint_compl_right.mono inf_le_right inf_le_right))
  rw [sup_inf_left,sup_compl_eq_top,inf_top_eq] at a1
  rw [sup_inf_inf_compl,inf_comm b a] at b1
  rw [a1,b1,ENNReal.toReal_add (fin _) (fin _),ENNReal.toReal_add (fin _) (fin _)]
  exact add_right_comm _ _ _ |>.trans (add_assoc _ _ _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.SamplerState
