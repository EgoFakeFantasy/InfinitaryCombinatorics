import InfinitaryCombinatorics.Forcing.Boolean.Mixing
import YesMetaZFC.Model.Boolean.Maximum

/-! The Mathlib algebra viewed through YesMetaZFC's interface. Unfolding a
weighted graph preserves both atomic values. Conversely every tree name
is represented up to Boolean equality by a small graph. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC.Model.Boolean BV_graph
universe u v
variable {B : Type u} [CompleteBooleanAlgebra B]

def algebra (B : Type u) [CompleteBooleanAlgebra B] : CB_alg B where
  le := (· ≤ ·)
  bot := ⊥
  le_refl := fun _ => le_rfl
  le_trans := fun h k => h.trans k
  le_antisymm := le_antisymm
  bot_le := fun _ => bot_le
  meet := (· ⊓ ·)
  imp := (· ⇨ ·)
  le_meet_iff := fun _ _ _ => le_inf_iff
  le_imp_iff := fun _ _ _ => le_himp_iff
  double_neg := fun a => by simp only [himp_bot, compl_compl]
  sup := fun p => sSup {x | p x}
  sup_le_iff := fun _ _ => sSup_le_iff

theorem algebra_top : (algebra B).top = ⊤ := by
  change (⊥ : B) ⇨ ⊥ = ⊤
  simp

theorem algebra_sup {I : Sort v} (f : I → B) : (algebra B).iSup f = ⨆ i, f i := rfl

theorem algebra_inf {I : Sort v} (f : I → B) : (algebra B).iInf f = ⨅ i, f i := by
  apply le_antisymm
  · exact le_iInf fun i => (algebra B).iInf_le f i
  · exact ((algebra B).le_iInf_iff _ _).mpr fun i => iInf_le f i

def tree (G : BV_name B) : G.Domain → Name B :=
  G.wf.fix fun a ih => .mk (G.Child a) (fun i => ih i i.2) (fun i => G.val i a)

def decode (G : BV_name B) := tree G G.root

omit [CompleteBooleanAlgebra B] in
theorem tree_step (G : BV_name B) (a : G.Domain) :
    tree G a = .mk (G.Child a) (fun i => tree G i) (fun i => G.val i a) := by
  rw [tree, WellFounded.fix_eq]

theorem tree_eq (G H : BV_name B) (a : G.Domain) (b : H.Domain) :
    Name.eqv (tree G a) (tree H b) = eq_aux (algebra B) G H a b := by
  induction a using G.wf.induction generalizing b with
  | h a ih =>
    rw [tree_step G a, tree_step H b, Name.eqv_mk, eq_aux_unfold]
    have step (c : G.Child a) (d : H.Child b) :
        Name.eqv (tree G c) (tree H d) = eq_aux (algebra B) G H c d := ih c c.2 d
    simp only [Name.weight, Name.child, Name.idx, algebra_inf, algebra_sup, step]
    rfl

theorem decode_eq (G H : BV_name B) :
    Name.eqv (decode G) (decode H) = bv_eq (algebra B) G H :=
  tree_eq G H G.root H.root

theorem decode_mem (G H : BV_name B) :
    Name.mem (decode G) (decode H) = bv_mem (algebra B) G H := by
  unfold decode
  rw [tree_step H H.root, Name.mem]
  simp only [Name.idx, Name.child, Name.weight, tree_eq]
  rfl

def encode : Name B → BV_name B
  | .mk _ f w => root_sum (algebra B).toSup_order (fun i => encode (f i)) w

/-- Testing against graph names suffices in both directions of the
bisimulation because the children on either side have graph representatives. -/
theorem represented (x : Name B) : Name.eqv x (decode (encode x)) = ⊤ := by
  induction x with
  | mk I f w ih =>
    let F := fun i => encode (f i)
    let G := root_sum (algebra B).toSup_order F w
    have test (H : BV_name B) : Name.mem (decode H) (decode G) =
        ⨆ i, w i ⊓ Name.eqv (decode H) (decode (F i)) := by
      rw [decode_mem, sum_mem]
      simp only [decode_eq]
      rfl
    change Name.eqv (.mk I f w) (decode G) = ⊤
    rw [Name.eqv_mk]
    apply top_unique
    apply le_inf
    · refine le_iInf fun i => le_himp_iff.mpr ?_
      change ⊤ ⊓ w i ≤ Name.mem (f i) (decode G)
      rw [← ih i]
      refine le_trans ?_ (Name.mem_left _ (decode (F i)) _)
      apply inf_le_inf_left
      rw [test]
      exact le_iSup_of_le i (by simp [F])
    · have e : decode G = .mk (G.Child G.root) (fun i => decode (G.at_node i))
          (fun i => G.val i G.root) := tree_step G G.root
      rw [e]
      simp only [Name.idx, Name.child, Name.weight]
      refine le_iInf fun j => le_himp_iff.mpr ?_
      have h : G.val j G.root ≤ Name.mem (decode (G.at_node j)) (decode G) := by
        rw [decode_mem]
        exact mem_root (algebra B) G j
      rw [test] at h
      refine (inf_le_right.trans h).trans (iSup_le fun i => le_iSup_of_le i (inf_le_inf_left _ ?_))
      rw [Name.symm (decode (G.at_node j)), ← top_inf_eq (Name.eqv _ _), ← ih i]
      exact Name.trans _ _ _


end InfinitaryCombinatorics.Forcing.Boolean
