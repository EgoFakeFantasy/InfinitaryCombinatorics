import Formalizations.CHBracket.CutChildren
import Formalizations.CHBracket.CutBackward

/-!
# Coherent requirements on a tree of assignments

The data consist of a cut, a product condition and a requested open
at each node. The request can be the whole poset at inactive leaves
and at internal nodes.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}

namespace Hom
variable {P Q : System S J} {m : Marking P Q} (π : Hom m)
variable {U V W A X Y F G H d e r : S.Domain}
variable {N E I D B : S.Domain}

structure Requests {P Q : System S J} {m : Marking P Q}
    (π : Hom m) (Y N E I D B : S.Domain) : Prop where
  cuts : Fn0_d N J I
  product : Fn0_d N P.B D
  goals : Fn0_d N π.dom B
  level : ∀ x i d, Rd_entry_d x i I → Rd_entry_d x d D → P.Level i d
  hit : ∀ x i d U, Rd_entry_d x i I → Rd_entry_d x d D → Rd_entry_d x U B → π.Hit Y i d U
  cut : ∀ x y i d e, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d x d D →
    Rd_entry_d y e D → P.Cut i e d

def Allows (Y I D B x U : S.Domain) : Prop :=
  ∃ i d A, Rd_entry_d x i I ∧ Rd_entry_d x d D ∧ Rd_entry_d x A B ∧ π.Refines Y i d A U

theorem allowed (N Y I D B : S.Domain) :
    ∃ H, ∀ x, S.mem x N → ∀ U, Q.Open U → (Rd_entry_d x U H ↔ π.Allows Y I D B x U) := by
  have Z := P.zf
  let C := Q.B
  let R := Q.R
  let L := Q.L
  let T := m.H
  let G := π.graph
  let K := kp_pair_l P.kp
  obtain ⟨X,u⟩ := union_two P.kp N π.dom
  obtainₛ H, _h, t := ⟪x, U ∈ X | ∃ i d A, rd_entry0_sat_l(x,i,I) ∧ rd_entry0_sat_l(x,d,D) ∧
    rd_entry0_sat_l(x,A,B) ∧ refines_sat_l(C,R,L,Y,G,T,i,d,A,U)⟫ using K
  exact ⟨H,fun x k U a => (t _ _).trans ((and_iff_right ((u _).mpr (.inl k))).trans
    (and_iff_right ((u _).mpr (.inr ((π.input _).mpr a)))))⟩

theorem read_allowed (t : π.Requests Y N E I D B)
    (g : π.Allows Y I D B x U) (u : Rd_entry_d x i I) (v : Rd_entry_d x d D)
    (a : Rd_entry_d x A B) : π.Refines Y i d A U := by
  obtain ⟨j,e,V,b,c,h,z⟩ := g
  have l := (fn0_function_l P.kp t.cuts).1.2 _ _ _ b u
  have r := (fn0_function_l P.kp t.product).1.2 _ _ _ c v
  have s := (fn0_function_l P.kp t.goals).1.2 _ _ _ h a
  subst j e V
  exact z

theorem realize (c : Q.Closed Y) (hw : S.IsOmega w) (t : π.Requests Y N E I D B)
    (wf : Backward.Founded S N E) (br : Backward.Branching S P.z w N E) :
    ∃ F, Fn0_d N π.dom F ∧
      (∀ x i d A U, Rd_entry_d x i I → Rd_entry_d x d D → Rd_entry_d x A B →
        Rd_entry_d x U F → π.Refines Y i d A U) ∧
      ∀ x y i U V, Rd_entry_d x y E → Rd_entry_d x i I →
        Rd_entry_d x U F → Rd_entry_d y V F →
          Backward.Continuation_d (S := S) Q.B Q.R Q.L i U V := by
  obtain ⟨H,h⟩ := π.allowed N Y I D B
  obtain ⟨F,s,g⟩ := Backward.solve P.z (B := Q.B) (R := Q.R) (L := Q.L)
    (I := I) (K := π.dom) (A := H) wf (by
      intro G l x k z
      obtain ⟨i,ik,u⟩ := t.cuts.2.1 _ k
      obtain ⟨d,_,v⟩ := t.product.2.1 _ k
      obtain ⟨A,_,a⟩ := t.goals.2.1 _ k
      obtain ⟨X,b,w'⟩ := br x k
      have req := t.hit x i d A u v a
      obtain ⟨U,r,p⟩ := π.family_step c hw b ik (t.level _ _ _ u v) req (F := G) (by
        intro y hy
        obtain ⟨n,e⟩ := (w' _).mp hy
        obtain ⟨V,q⟩ := z _ n e
        obtain ⟨m',b',j,_⟩ := l _ n _ q
        obtain ⟨i',d',A',_,v',_,s'⟩ := (h y n V ((π.input _).mp m')).mp b'
        exact ⟨V,q,fun _ y' => (j _ y').symm,i',d',s'.1,t.cut _ _ _ _ _ e u v v'⟩)
      refine ⟨U,(π.input _).mpr r.1.2.1,(h _ k _ r.1.2.1).mpr ⟨i,d,A,u,v,a,r⟩,?_⟩
      intro y m' e
      obtain ⟨V,q,k'⟩ := p _ ((w' _).mpr ⟨m',e⟩)
      exact ⟨V,q,fun j t' => (fn0_function_l P.kp t.cuts).1.2 _ _ _ u t' ▸ k'⟩)
  refine ⟨F,s,?_,?_⟩
  · intro x i d A U u v a b
    obtain ⟨k,m'⟩ := s.bound_l b
    exact π.read_allowed t ((h x k U ((π.input _).mp m')).mp (g _ k _ b).2.1) u v a
  intro x y i U V e u a b
  obtain ⟨W,p,q⟩ := (g _ (s.bound_l a).1 _ a).2.2.2 y (s.bound_l b).1 e
  have eq := (fn0_function_l P.kp s).1.2 _ _ _ p b
  exact eq ▸ q _ u

end Hom
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
