import SquareReduction
import YesMetaZFC.SetTheory.Ord.FiniteParameterOrder

/-! # Finitary closure inside an arbitrary ground

An instruction is a triple (support, output, label). The label allows
different occurrences of the same instruction in a well-order. A hull
uses a fixed stock B and a varying initial segment s of new instructions.
Finiteness here, including compactness of finite sets along a directed
union, is interpreted in the ground. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Fine
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
open InfinitaryCombinatorics.Jensen.Square
variable {ω U B s t e p q i X Y D : M.Domain}

set_predicate Rule_d / rule_m (e p q) in M :=
  ⟪∃ k, Rd_triple_d(e,p,q,k)⟫

set_predicate Shut_d / shut_m (s X) in M :=
  ⟪∀ e ∈ s, ∀ p q, Rule_d(e,p,q) → Formula.satisfies_subset_iff(p,X) →
    Formula.satisfies_subset_iff(q,X)⟫

set_predicate On_d / on_m (e X) in M :=
  ⟪∃ p q, Rule_d(e,p,q) ∧ Formula.satisfies_subset_iff(p,X)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Stock_d / stock_m (ω U B) in M using I :=
  ⟪∀ e ∈ B, ∃ p q, Rule_d(e,p,q) ∧ Formula.satisfies_subset_iff(p,U) ∧
    Formula.satisfies_subset_iff(q,U) ∧ Finite_d(ω,p) ∧ Finite_d(ω,q)⟫

set_predicate Contains_d / contains_m (B s i p q X) in M :=
  ⟪Formula.satisfies_subset_iff(i,X) ∧ Formula.satisfies_subset_iff(p,X) ∧
    Formula.satisfies_subset_iff(q,X) ∧ Shut_d(B,X) ∧ Shut_d(s,X)⟫

set_predicate Hull_d / hull_m (U B s i p q X) in M :=
  ⟪Formula.satisfies_subset_iff(X,U) ∧ Contains_d(B,s,i,p,q,X) ∧
    ∀ Y, Contains_d(B,s,i,p,q,Y) → Formula.satisfies_subset_iff(X,Y)⟫

theoremₛ rule_unique {a b} (r : Rule_d e p q) (r' : Rule_d e a b) :
    p = a ∧ q = b := by
  obtain ⟨_,h⟩ := r
  obtain ⟨_,g⟩ := r'
  have he := pc_triple_inj_l h g
  exact ⟨he.1,he.2.1⟩

variable {Z : M.Models ZF}

theoremₛ Stock_d.read (data : Stock_d (pairs Z) ω U B)
    (eb : M.mem e B) (r : Rule_d e p q) :
    M.MemberSubset p U ∧ M.MemberSubset q U ∧ Finite_d (pairs Z) ω p ∧ Finite_d (pairs Z) ω q := by
  obtain ⟨a,b,h,t⟩ := data e eb
  obtain ⟨rfl,rfl⟩ := rule_unique r h
  exact t

theoremₛ Stock_d.shut (data : Stock_d (pairs Z) ω U B) : Shut_d B U :=
  fun _ h _ _ r _ => (data.read h r).2.1

theoremₛ Shut_d.mono (h : Shut_d s X) (ts : M.MemberSubset t s) : Shut_d t X :=
  fun e he => h e (ts e he)

theoremₛ On_d.mono (h : On_d e X) (xy : M.MemberSubset X Y) : On_d e Y :=
  h.imp fun _ a => a.imp fun _ b => ⟨b.1,fun x hx => xy x (b.2 x hx)⟩

theoremₛ Shut_d.raise (h : Shut_d t X)
    (step : ∀ e, M.mem e s → On_d e X → M.mem e t) : Shut_d s X :=
  fun e es a b r sub => h e (step e es ⟨a,b,r,sub⟩) a b r sub

theoremₛ hull_exists (Z : M.Models ZF) (b : Shut_d B U) (c : Shut_d s U)
    (hi : M.MemberSubset i U) (hp : M.MemberSubset p U) (hq : M.MemberSubset q U) :
    ∃ X, Hull_d U B s i p q X := by
  obtainₛ X, read := ⟪x ∈ U | ∀ Y, Contains_d(B,s,i,p,q,Y) → x ∈ Y⟫
  have sub : M.MemberSubset X U := fun x hx => ((read x).mp hx).1
  have least Y (d : Contains_d B s i p q Y) : M.MemberSubset X Y :=
    fun x hx => ((read x).mp hx).2 Y d
  have closed {a} (au : Shut_d a U) (f : ∀ Y, Contains_d B s i p q Y → Shut_d a Y) :
      Shut_d a X := by
    intro e ea m n r mx z zn
    exact (read z).mpr ⟨au e ea m n r (fun y hy => sub y (mx y hy)) z zn,
      fun Y d => f Y d e ea m n r (fun y hy => least Y d y (mx y hy)) z zn⟩
  exact ⟨X,sub,⟨fun x hx => (read x).mpr ⟨hi x hx,fun _ d => d.1 x hx⟩,
    fun x hx => (read x).mpr ⟨hp x hx,fun _ d => d.2.1 x hx⟩,
    fun x hx => (read x).mpr ⟨hq x hx,fun _ d => d.2.2.1 x hx⟩,
    closed b (fun _ d => d.2.2.2.1),closed c (fun _ d => d.2.2.2.2)⟩,least⟩

theoremₛ Hull_d.unique (Z : M.Models ZF) (h : Hull_d U B s i p q X)
    (g : Hull_d U B s i p q Y) : X = Y :=
  Z.1.eq_of_same_members _ _ fun x => ⟨h.2.2 _ g.2.1 x,g.2.2 _ h.2.1 x⟩

theoremₛ Hull_d.below (h : Hull_d U B s i p q X) {V j r w}
    (g : Hull_d V B t j r w Y) (st : M.MemberSubset s t)
    (iy : M.MemberSubset i Y) (py : M.MemberSubset p Y) (qy : M.MemberSubset q Y) :
    M.MemberSubset X Y :=
  h.2.2 Y ⟨iy,py,qy,g.2.1.2.2.2.1,g.2.1.2.2.2.2.mono st⟩

theoremₛ Hull_d.restrict (Z : M.Models ZF) (h : Hull_d U B s i p q X) (ts : M.MemberSubset t s)
    (supp : ∀ e, M.mem e s → On_d e X → M.mem e t) : Hull_d U B t i p q X := by
  refine ⟨h.1,⟨h.2.1.1,h.2.1.2.1,h.2.1.2.2.1,h.2.1.2.2.2.1,h.2.1.2.2.2.2.mono ts⟩,?_⟩
  intro Y hy
  obtainₛ A, cut := ⟪x ∈ X | x ∈ Y⟫
  have meet {a} (ax : Shut_d a X) (ay : ∀ e, M.mem e a → On_d e X →
      ∀ m n, Rule_d e m n → M.MemberSubset m Y → M.MemberSubset n Y) :
      Shut_d a A := by
    intro e ea m n r ma z zn
    have mx : M.MemberSubset m X := fun u hu => ((cut u).mp (ma u hu)).1
    exact (cut z).mpr ⟨ax e ea m n r mx z zn,ay e ea ⟨m,n,r,mx⟩ m n r
      (fun u hu => ((cut u).mp (ma u hu)).2) z zn⟩
  have xa := h.2.2 A ⟨fun x hx => (cut x).mpr ⟨h.2.1.1 x hx,hy.1 x hx⟩,
    fun x hx => (cut x).mpr ⟨h.2.1.2.1 x hx,hy.2.1 x hx⟩,
    fun x hx => (cut x).mpr ⟨h.2.1.2.2.1 x hx,hy.2.2.1 x hx⟩,
    meet h.2.1.2.2.2.1 (fun e eb _ => hy.2.2.2.1 e eb),
    meet h.2.1.2.2.2.2 (fun e es a => hy.2.2.2.2 e (supp e es a))⟩
  exact fun x hx => ((cut x).mp (xa x hx)).2

end InfinitaryCombinatorics.Jensen.Fine
