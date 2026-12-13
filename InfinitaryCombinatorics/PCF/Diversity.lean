import InfinitaryCombinatorics.PCF.HistoryBound

/-! Descend to a minimal bound for a family of pairwise distinct rows
modulo a countably complete ideal. Colouring the strict predecessors
reduces the successor-size obstruction to the history bound. -/
namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I X Y : Type u} {a : I → Cardinal.{u}} {J : Ideal I}
  {μ σ κ ρ L : Cardinal.{u}} {g : Section a}

def ModLT (J : Ideal I) (v w : Section a) := J.Eventually (fun i => v i < w i)

def Diverse (J : Ideal I) (g : Section a) (d : X → Section a) :=
  (∀ x, ModLT J (d x) g) ∧ ∀ x y, x ≠ y → J.Small (fun i => d x i = d y i)

def Sparse (J : Ideal I) (g : Section a) (L : Cardinal.{u}) :=
  ¬ ∃ d : Point (Order.succ L) → Section a, Diverse J g d

theorem modLT_wf (hj : J.IsProper) (hc : SetIdeal.CompleteBelow J σ) (hu : ℵ₀ < σ) :
    WellFounded (ModLT (a := a) J) := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  rintro ⟨f,hf⟩
  let A (n : ℕ) : Set I := {i | ¬ f (n+1) i < f n i}
  have ha : #(range A) < σ :=
    (le_aleph0_iff_set_countable.mpr (countable_range A)).trans_lt hu
  apply hj
  apply J.subset_small (hc ha (fun x : range A => x.val)
    (by rintro ⟨_,n,rfl⟩; exact hf n))
  intro i _
  obtain ⟨_,⟨n,rfl⟩,h⟩ := wellFounded_lt.has_min (range (fun n => f n i))
    (range_nonempty _)
  exact mem_iUnion.mpr ⟨⟨A n,mem_range_self n⟩,h _ (mem_range_self (n+1))⟩

theorem greedy_color {R : Y → Y → Prop} (hw : WellFounded R)
    (hs : ∀ y, #{x | R x y} < #X) : ∃ c : Y → X, ∀ x y, R x y → c x ≠ c y := by
  classical
  have fresh (y : Y) (v : ∀ x, R x y → X) : ∃ z : X, ∀ x h, v x h ≠ z := by
    by_contra! h
    have sur : Function.Surjective (fun x : {x | R x y} => v x.val x.property) := by
      intro z
      obtain ⟨x,hx,e⟩ := h z
      exact ⟨⟨x,hx⟩,e⟩
    exact (hs y).not_ge (mk_le_of_surjective sur)
  let c := hw.fix (C := fun _ => X) (fun y v => (fresh y v).choose)
  refine ⟨c,fun x y h => ?_⟩
  have e : c y = (fresh y (fun z _ => c z)).choose := WellFounded.fix_eq _ _ _
  rw [e]
  exact (fresh y (fun z _ => c z)).choose_spec x h

theorem minimal_diverse (hm : μ.IsStrongLimit) (hu : ℵ₀ < μ) (hi : #I < μ)
    (hl : μ ≤ #X) (hw : WellFounded (ModLT (a := a) J))
    (h : ∃ g, ∃ d : X → Section a, Diverse J g d) :
    ∃ g, Sparse J g #X ∧ ∃ d : X → Section a, Diverse J g d := by
  classical
  obtain ⟨b,hb,hmin⟩ := hw.has_min {g | ∃ d : X → Section a, Diverse J g d} h
  refine ⟨b,?_,hb⟩
  rintro ⟨v,hv⟩
  let Z := Point (Order.succ #X)
  let R (x y : Z) := ModLT J (v x) (v y)
  have hs (y : Z) : #{x | R x y} < #X := by
    by_contra! he
    obtain ⟨e⟩ := (show Nonempty (X ↪ {x | R x y}) from he)
    apply hmin _ _ (hv.1 y)
    exact ⟨fun x => v (e x).val,fun x => (e x).property,fun x z hx =>
      hv.2 _ _ (fun eq => hx (e.injective (Subtype.ext eq)))⟩
  obtain ⟨c,hc⟩ := greedy_color (R := R) (InvImage.wf v hw) hs
  let F (x : X) := {y | c y = x}
  have hf (x : X) : #(F x) ≤ #X := by
    refine (history_bound hm hu hi (fun z : F x => v z.val) ?_).le.trans hl
    intro y z hyz
    by_contra! hn
    apply hc y.val z.val _ (y.property.trans z.property.symm)
    apply J.subset_small (hv.2 y.val z.val (fun e => hyz (Subtype.ext e)))
    exact fun i h => le_antisymm (hn i) (le_of_not_gt h)
  have bound := union_size (hu.le.trans hl) le_rfl hf
  have he : (⋃ x, F x) = Set.univ := eq_univ_of_forall fun y => mem_iUnion.mpr ⟨c y,rfl⟩
  rw [he,mk_univ] at bound
  exact (Order.lt_succ #X).not_ge ((mk_ord_toType _).symm.trans_le bound)

end InfinitaryCombinatorics.PCF
