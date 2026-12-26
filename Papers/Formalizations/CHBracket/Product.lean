import Formalizations.CHBracket.Reflection

/-!
# Reading a finite partition through two successive Boolean maps

The construction is independent of the choice of the final condition.
Restriction to a cone takes place after we have made the product decisions.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket
open Set Forcing
noncomputable section
variable {P Q V C : Type} [Preorder P] [Preorder Q]

namespace Window
variable (W : Window Q P)

def square : Window (Q × Q) (P × P) where
  emb a := (W.emb a.1,W.emb a.2)
  mono _ _ l := ⟨W.mono l.1,W.mono l.2⟩
  refine q r l := by
    obtain ⟨u,hu,lu⟩ := W.refine q.1 r.1 l.1
    obtain ⟨v,hv,lv⟩ := W.refine q.2 r.2 l.2
    exact ⟨(u,v),⟨hu,hv⟩,lu,lv⟩

theorem res_exists :
    ∃ f : BoundedLatticeHom (Completion P) (Completion Q),
      ∀ q a, cone q ≤ f a ↔ cone (W.emb q) ≤ a := by
  let D : Set (Q × Completion P) := {u | cone (W.emb u.1) ≤ u.2}
  have ok : FilterTable D :=
    by
      constructor <;> simp only [D,mem_ofPred_eq]
      · exact fun _ => le_top
      · exact fun q h => cone_pos (W.emb q) (bot_unique h)
      · exact fun l e => (cone_mono (W.mono l)).trans e
      · exact fun l e => le_trans e l
      · exact fun a b => le_inf a b
  obtain ⟨f,hf⟩ := ok.extension
  refine ⟨f,fun q a => ⟨fun le => ?_,hf q a⟩⟩
  by_contra bad
  obtain ⟨r,lr,hr⟩ := below_compl bad
  obtain ⟨t,lt,ht⟩ := W.refine _ _ lr
  have both := le_inf ((cone_mono lt).trans le) (hf t aᶜ ((cone_mono ht).trans hr))
  rw [map_compl',inf_compl_eq_bot] at both
  exact cone_pos _ (bot_unique both)

def res := W.res_exists.choose

theorem res_iff (q : Q) (a : Completion P) :
    cone q ≤ W.res a ↔ cone (W.emb q) ≤ a := W.res_exists.choose_spec q a

end Window

namespace ProductPartition

theorem finite_union {B A : Type} [CompleteLattice B] [CompleteLattice A]
    {D : Type} [Finite D] (f : BoundedLatticeHom B A) (g : D → B) :
    f (⨆ i, g i) = ⨆ i, f (g i) := by
  let := Fintype.ofFinite D
  rw [← Finset.sup_univ_eq_iSup,← Finset.sup_univ_eq_iSup,map_finset_sup]
  rfl

def restrict [Finite C] (A : ProductPartition P C) (W : Window Q P) :
    ProductPartition Q C where
  val e := W.square.res (A.val e)
  total := by rw [← finite_union,A.total,map_top]
  disjoint e f ne := by rw [← map_inf,A.disjoint _ _ ne,map_bot]

theorem restrict_event [Finite C] (A : ProductPartition P C) (W : Window Q P) (D : Set C) :
    (A.restrict W).event D = W.square.res (A.event D) := by
  have eq := finite_union W.square.res (fun e : D => A.val e.val)
  rw [iSup_subtype,iSup_subtype] at eq
  exact eq.symm

/-- Events in a row are taken with the actual ordered pair of vertices. -/
def palette (h : Measure V P) (c : PairColoring V C) :
    BoundedLatticeHom (Set C) (V → Completion P) where
  toFun D i := h {j | c.color i j ∈ D}
  map_inf' D E := funext fun i => map_inf h {j | c.color i j ∈ D} {j | c.color i j ∈ E}
  map_sup' D E := funext fun i => map_sup h {j | c.color i j ∈ D} {j | c.color i j ∈ E}
  map_top' := funext fun _ => map_top h
  map_bot' := funext fun _ => map_bot h

def induced [Finite C] (f : BoundedLatticeHom (Set C) (Completion (P × P))) :
    ProductPartition P C where
  val e := f {e}
  total := by
    rw [← finite_union]
    have eq : (⨆ e : C, ({e} : Set C)) = ⊤ := by
      exact top_unique fun i _ => (le_iSup (fun e => ({e} : Set C)) i :
        ({i} : Set C) ⊆ _) (mem_singleton _)
    rw [eq,map_top]
  disjoint e e' ne := by
    have eq : ({e} : Set C) ⊓ {e'} = ⊥ :=
      eq_empty_iff_forall_notMem.mpr fun _ h => ne ((mem_singleton_iff.mp h.1).symm.trans
        (mem_singleton_iff.mp h.2))
    rw [← map_inf,eq,map_bot]

theorem induced_event [Finite C] (f : BoundedLatticeHom (Set C) (Completion (P × P))) (D : Set C) :
    (induced f).event D = f D := by
  have eq : (⨆ i : D, ({i.val} : Set C)) = D := by
    refine le_antisymm (iSup_le fun i => singleton_subset_iff.mpr i.property) ?_
    exact fun i hi => (le_iSup (fun a : D => ({a.val} : Set C)) ⟨i,hi⟩ :
      ({i} : Set C) ⊆ _) (mem_singleton _)
  have e := finite_union f (fun i : D => ({i.val} : Set C))
  rw [eq,iSup_subtype] at e
  exact e.symm

end ProductPartition

abbrev Reader (V P : Type) [Preorder P] :=
  BoundedLatticeHom (V → Completion P) (Completion (P × P))

def productColors [Finite C] (h : Measure V P) (R : Reader V P) (c : PairColoring V C) :=
  ProductPartition.induced (R.comp (ProductPartition.palette h c))

theorem product_test [Finite C] (h : Measure V P) (R : Reader V P) (c : PairColoring V C)
    (W : Window Q P) (p q : Q) (D : Set C) :
    cone (p,q) ≤ ((productColors h R c).restrict W).event D ↔
    cone (W.emb p,W.emb q) ≤ R (fun i => h {j | c.color i j ∈ D}) := by
  rw [ProductPartition.restrict_event,W.square.res_iff,productColors,ProductPartition.induced_event]
  rfl

end
end InfinitaryCombinatorics.Formalizations.CHBracket
