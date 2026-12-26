import DiamondStatement
import MorassSelect

/-! # The least missed target and club

Use one internal well-order throughout the recursion. At i, take the
first missed pair for the history restricted to i. The rule defaults
to the empty set when no such pair exists. Only comparisons below i
enter the test, even when the ambient sequence is longer.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Diamond
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square InfinitaryCombinatorics.Jensen.Fine
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}

set_predicate First_d / firstDiamond_m (A L κ S D p) in M :=
  ⟪p ∈ A ∧ Bad_d(κ,S,D,p) ∧ ∀ q ∈ A, rd_entry0_sat_l(q,p,L) → ¬ Bad_d(κ,S,D,q)⟫

theoremₛ first_ex (Z : M.Models ZF) (o : Order L A)
    (ex : ∃ p, M.mem p A ∧ Bad_d κ S D p) : ∃ p, First_d A L κ S D p := by
  obtainₛ B, read := ⟪p ∈ A | Bad_d(κ,S,D,p)⟫
  obtain ⟨p,b,min⟩ := o.least B (fun _ m => ((read _).mp m).1)
    (ex.imp fun _ m => (read _).mpr m)
  obtain ⟨pa,f⟩ := (read _).mp b
  refine ⟨p,pa,f,fun q qa qp w => ?_⟩
  rcases min q ((read _).mpr ⟨qa,w⟩) with rfl|pq
  · exact o.irr _ pa qp
  exact o.asymm pa qa pq qp

theoremₛ First_d.unique (h : First_d A L κ S D p) (g : First_d A L κ S D q)
    (o : Order L A) : p = q := by
  rcases o.cmp h.1 g.1 with e|e|e
  · exact e
  · exact (g.2.2 _ h.1 e h.2.1).elim
  exact (h.2.2 _ g.1 e g.2.1).elim

theoremₛ First_d.grows (h : First_d A L κ S D p) (gr : Grows_d A L U R)
    (o : Order R U) : First_d U R κ S D p := by
  refine ⟨gr.1 _ h.1,h.2.1,?_⟩
  intro q qu qp
  have qa := gr.down o qu h.1 qp
  exact h.2.2 _ qa ((gr.test qa h.1).mp qp)

theoremₛ First_d.compare (hw : M.IsOmega ω) (l : Layer_d (pairs Z) ω γ A L)
    (r : Layer_d (pairs Z) ω δ U R)
    (h : First_d A L κ S D p) (g : First_d U R κ S D q) : p = q := by
  rcases l.compare r hw with ⟨_,rfl,rfl⟩|⟨d,_⟩|⟨d,_⟩
  · exact h.unique g (l.well hw)
  · exact (h.grows (l.grows r hw d) (r.well hw)).unique g (r.well hw)
  exact h.unique (g.grows (r.grows l hw d) (l.well hw)) (l.well hw)

theoremₛ bad_congr (s : ∀ a, M.mem a i → (M.mem a S ↔ M.mem a T))
    (r : ∀ a, M.mem a i → ∀ y, Rd_entry_d a y D ↔ Rd_entry_d a y F) :
    Bad_d i S D p ↔ Bad_d i T F p := by
  have h x C (c : Oc_club_d i C) : Hit_d S D x C ↔ Hit_d T F x C := by
    rw [hit_iff,hit_iff]
    constructor
    · rintro ⟨a,ac,m,y,e,v⟩
      have ai := c.1.1 _ ac
      exact ⟨a,ac,(s _ ai).mp m,y,(r _ ai _).mp e,v⟩
    rintro ⟨a,ac,m,y,e,v⟩
    have ai := c.1.1 _ ac
    exact ⟨a,ac,(s _ ai).mpr m,y,(r _ ai _).mpr e,v⟩
  rw [bad_iff,bad_iff]
  constructor
  · rintro ⟨x,C,k,m,c,n⟩
    exact ⟨x,C,k,m,c,mt (h x C c).mpr n⟩
  rintro ⟨x,C,k,m,c,n⟩
  exact ⟨x,C,k,m,c,mt (h x C c).mp n⟩

theoremₛ First_d.change (h : First_d A L i S D p)
    (s : ∀ a, M.mem a i → (M.mem a S ↔ M.mem a T))
    (r : ∀ a, M.mem a i → ∀ y, Rd_entry_d a y D ↔ Rd_entry_d a y F) :
    First_d A L i T F p :=
  ⟨h.1,(bad_congr s r).mp h.2.1,fun _ m e => mt (bad_congr s r).mpr (h.2.2 _ m e)⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Rule_d / ruleDiamond_m (A L κ S F z) in M using I :=
  ⟪∀ i ∈ κ, Formula.satisfies_isDomain_iff(i,F) →
      z ⊆ i ∧ ∀ p, First_d(A,L,i,S,F,p) → ∃ C, kpair0_sat_l(p,z,C)⟫

theoremₛ total (Z : M.Models ZF) (o : Order L A) (ko : M.IsOrdinal κ)
    (pow : M.IsPowerSetOf P κ) (S F : M.Domain) :
    ∃ z, M.mem z P ∧ Rule_d (pairs Z) A L κ S F z := by
  obtainₛ e,empty := ⟪∅[M]⟫
  by_cases ex : ∃ i p, M.mem i κ ∧ M.IsDomainOf (pairs Z) i F ∧ First_d A L i S F p
  · obtain ⟨i,p,ik,dom,t⟩ := ex
    obtain ⟨x,C,k,sub,_⟩ := bad_iff.mp t.2.1
    refine ⟨x,(pow _).mpr (fun y m => ko.transitive _ ik _ (sub _ m)),?_⟩
    intro j _ d
    obtain rfl := d.eq Z.1 dom
    refine ⟨sub,fun q h => ?_⟩
    obtain rfl := t.unique h o
    exact ⟨C,k⟩
  exact ⟨e,(pow _).mpr (fun x m => (empty x m).elim),fun i ik d =>
    ⟨fun x m => (empty x m).elim,fun p h => (ex ⟨i,p,ik,d,h⟩).elim⟩⟩

structure Run (κ S P D A L : M.Domain) : Prop where
  fn : Fn0_d κ P D
  sub : ∀ i y, Rd_entry_d i y D → M.MemberSubset y i
  first : ∀ i, M.mem i κ → ∀ p, First_d A L i S D p →
    ∀ x C, KPair_d M p x C → Rd_entry_d i x D

theoremₛ run (base : Base Z ω κ) (o : Order L A)
    (pow : M.IsPowerSetOf P κ) (S : M.Domain) : ∃ D, Run κ S P D A L := by
  let ρ : Env M 4 := (⟨fun _ => A,fun _ => A⟩ : Env M 1) |>.push L |>.push κ |>.push S
  let φ : BinarySchema 4 := {code :=
    closedₛ (ruleDiamond_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read F z : φ.denote ρ F z ↔ Rule_d (pairs Z) A L κ S F z :=
    readₛ ruleDiamond_sat_l (pairs Z) Z.1 ..
  obtain ⟨D,fn,step⟩ := select_sequence Z base.choice φ ρ base.ord
    (U := P) (fun F => (total Z o base.ord pow S F).imp fun z h => ⟨h.1,(read _ _).mpr h.2⟩)
  have f := fn0_of_function_l (ZF.modelsKP Z) fn
  refine ⟨D,f,?_,?_⟩
  · intro i y e
    obtain ⟨F,r,b⟩ := step _ _ e
    have ik := (f.bound_l e).1
    exact ((read _ _).mp b i ik (r.isDomainOf fn.2.1 (base.ord.transitive _ ik))).1
  intro i ik p t x C k
  obtain ⟨y,_,e⟩ := fn.2.2 _ ik
  obtain ⟨F,r,b⟩ := step _ _ e
  have d := r.isDomainOf fn.2.1 (base.ord.transitive _ ik)
  have h := t.change (T := S) (F := F) (fun _ _ => Iff.rfl) (fun a ai z =>
    ((r.2 a z).trans (and_iff_right ai)).symm)
  obtain ⟨_,b'⟩ := ((read _ _).mp b i ik d).2 p h
  exact (kpair_injective_l M b' k).1 ▸ e


end InfinitaryCombinatorics.Jensen.Diamond
