import MorassInjectionTable

/-! # Nested hulls for the terminal labels

All parameters except β are shared. A later hull containing β
therefore contains the whole earlier hull for β. Even the empty
ordinal seed supplies the injection needed to capture predecessors.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Morass
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate LabelParameters_d / labelParameters_m (κ G β p) in M :=
  ⟪∀ x, x ∈ p ↔ Same_d(x,κ) ∨ Same_d(x,G) ∨ Same_d(x,β)⟫

set_predicate TerminalHull_d / terminalHull_m (U B E κ G β i X) in M :=
  ⟪∃ p, LabelParameters_d(κ,G,β,p) ∧ Hull_d(U,B,E,i,p,p,X)⟫

theoremₛ label_parameters (Z : M.Models ZF) (hw : M.IsOmega ω) (κ G β : M.Domain) :
    ∃ p, Finite_d (pairs Z) ω p ∧ LabelParameters_d κ G β p := by
  obtain ⟨T,ft,t⟩ := singleton_ex Z hw κ
  obtainₛ S, s := ⟪T ∪ {G}⟫
  obtainₛ p, a := ⟪S ∪ {β}⟫
  refine ⟨p,ZF.finite_insert_l (pairs Z) Z hw
    (ZF.finite_insert_l (pairs Z) Z hw ft s) a,?_⟩
  intro x
  rw [a x,s x,t x,or_assoc]
  rfl

theoremₛ LabelParameters_d.sub (d : LabelParameters_d κ G β p)
    (k : M.mem κ X) (g : M.mem G X) (b : M.mem β X) : M.MemberSubset p X := by
  intro x m
  rcases (d x).mp m with rfl|rfl|rfl
  · exact k
  · exact g
  exact b

theoremₛ TerminalHull_d.nested (a : TerminalHull_d U B E κ G α i X)
    (b : TerminalHull_d U B E κ G β j Y) (ij : M.MemberSubset i j)
    (ay : M.mem α Y) : M.MemberSubset X Y := by
  obtain ⟨_,d,h⟩ := a
  obtain ⟨_,e,g⟩ := b
  have py := d.sub (g.2.1.2.1 _ ((e _).mpr (.inl rfl)))
    (g.2.1.2.1 _ ((e _).mpr (.inr (.inl rfl)))) ay
  exact h.below g (sub_id _) (sub_comp ij g.2.1.1) py py

theoremₛ InjectionTable_d.capture (table : InjectionTable_d (pairs Z) κ θ G)
    (good : RegularLevel Z ω U L B W E) (read : Reads U E)
    (ku : M.mem κ U) (gu : M.mem G U) (bu : M.mem β U)
    (bt : M.mem β θ) (ab : M.mem α β) :
    ∃ y, M.mem y κ ∧ ∀ i X, M.mem y i → TerminalHull_d U B E κ G β i X → M.mem α X := by
  obtain ⟨p,_,d⟩ := label_parameters Z good.hw κ G β
  obtainₛ a, empty := ⟪∅[M]⟫
  have pu := d.sub ku gu bu
  obtain ⟨T,h⟩ := good.hull (i := a) (fun x m => (empty x m).elim) pu pu
  have gx := h.2.1.2.1 G ((d _).mpr (.inr (.inl rfl)))
  have bx := h.2.1.2.1 β ((d _).mpr (.inr (.inr rfl)))
  obtain ⟨y,yk,v⟩ := table.recover good.tr read h.1 h.2.1.2.2.2.2 gx bt bx ab
  refine ⟨y,yk,?_⟩
  intro i X yi g
  have b : TerminalHull_d U B E κ G β a T := ⟨p,d,h⟩
  obtain ⟨q,e,r⟩ := g
  have tx := b.nested (show TerminalHull_d U B E κ G β i X from ⟨q,e,r⟩)
    (fun x m => (empty x m).elim) (r.2.1.2.1 _ ((e _).mpr (.inr (.inr rfl))))
  exact v X tx r.1 r.2.1.2.2.2.2 (r.2.1.1 _ yi)

end InfinitaryCombinatorics.Jensen.Morass
