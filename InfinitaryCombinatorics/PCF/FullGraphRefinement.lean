import InfinitaryCombinatorics.PCF.Localization

/-!
# Pasting height choices without losing the size of any trace

At most κ prescriptions, each on at least κ sites, have disjoint
refinements of size κ. This works at singular κ as well.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X : Type u} {κ : Cardinal.{u}}

/-- Marriage with arbitrarily large reservoirs. No regularity of κ
or disjointness of the reservoirs is needed. -/
theorem full_graph_samples [Nonempty X] (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ)
    (T : X → Set I) (ht : ∀ x, κ ≤ #(T x)) :
    ∃ e : X × Point κ ↪ I, ∀ x i, e (x,i) ∈ T x := by
  classical
  letI : Nonempty (Point κ) :=
    mk_ne_zero_iff.mp (by rw [Point,mk_ord_toType]; exact (aleph0_pos.trans_le hk).ne')
  have hb : #(X × Point κ) ≤ κ := by
    rw [mk_prod,mk_ord_toType]
    simpa only [lift_id] using (mul_le_mul' hx (le_refl κ)).trans_eq (mul_eq_self hk)
  obtain ⟨r⟩ : Nonempty ((X × Point κ) ↪ Point κ) := hb.trans_eq (mk_ord_toType _).symm
  let w (i : Point κ) := (Function.invFun r i).1
  have step (i : Point κ) (v : Iio i → I) : ∃ z ∈ T (w i), z ∉ range v := by
    by_contra! h
    exact (initial_small i).not_ge ((ht _).trans
      ((mk_le_mk_of_subset h).trans mk_range_le))
  choose F hF hne using step
  let W : WellFounded ((· < ·) : Point κ → Point κ → Prop) := wellFounded_lt
  let G (i : Point κ) (v : ∀ j, j < i → I) := F i (fun t => v t.val t.property)
  let d : Point κ → I := W.fix (C := fun _ => I) G
  have eq (i : Point κ) : d i = F i (fun t => d t.val) := W.fix_eq (C := fun _ => I) G i
  have hn {i j} (h : i < j) : d i ≠ d j := by
    intro he
    exact hne j (fun t => d t.val) ⟨⟨i,h⟩,he.trans (eq j)⟩
  have hi : Function.Injective d := by
    intro i j he
    exact le_antisymm (le_of_not_gt fun h => hn h he.symm) (le_of_not_gt fun h => hn h he)
  refine ⟨r.trans ⟨d,hi⟩,fun x i => ?_⟩
  change d (r (x,i)) ∈ T x
  rw [eq]
  have ha : w (r (x,i)) = x := congrArg Prod.fst
    (Function.leftInverse_invFun r.injective (x,i))
  simpa only [ha] using hF (r (x,i)) (fun t => d t.val)

/-- A single total height graph can agree with every prescription
on a full-size subset of its own set of sites. -/
theorem full_graph_refinement [Nonempty X] (hk : ℵ₀ ≤ κ) (hx : #X ≤ κ)
    (T : X → Set I) (ht : ∀ x, κ ≤ #(T x)) (f : X → I → ℕ) :
    ∃ d : I → ℕ, ∀ x, κ ≤ #{i ∈ T x | d i = f x i} := by
  classical
  letI : Nonempty (Point κ) :=
    mk_ne_zero_iff.mp (by rw [Point,mk_ord_toType]; exact (aleph0_pos.trans_le hk).ne')
  obtain ⟨e,he⟩ := full_graph_samples hk hx T ht
  let d (i) := f (Function.invFun e i).1 i
  refine ⟨d,fun x => ?_⟩
  let r (t : Point κ) : {i ∈ T x | d i = f x i} :=
    ⟨e (x,t),he x t,by simp only [d,Function.leftInverse_invFun e.injective (x,t)]⟩
  have hi : Function.Injective r := by
    intro i j h
    exact congrArg Prod.snd (e.injective (congrArg Subtype.val h))
  exact (mk_ord_toType _).symm.trans_le (mk_le_of_injective hi)

end InfinitaryCombinatorics.PCF
