import Formalizations.CHBracket.PackingLocal

/-!
# Backwards induction through an internal finite pattern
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
namespace Packing
open Transfer
variable {k B R L N E I D W A H Y X U V Z₀ F G C K J O T Q P M
  p q r s x y z i j a b c t u v n m f g h l e α β γ δ : S.Domain}
variable (π : Filtration S)

/-- The local hypotheses on the values at the nodes. They are
independent of the operation used to combine child conditions. -/
structure Values (N E I D F Y : S.Domain) : Prop where
  target : Open_d (S := S) π.B π.R Y
  nodes : ∀ x s, Rd_entry_d x s D → π.Has s
  level : ∀ x i, Rd_entry_d x i I → π.Valid i
  rise : ∀ x y i j, Rd_entry_d x y E → Rd_entry_d x i I → Rd_entry_d y j I → S.mem i j
  down : ∀ x i s U, S.mem x N → Stamp_d (S := S) I D F x i s U → Open_d (S := S) π.B π.R U
  stop : ∀ x s U, S.mem x N → Stamp_d (S := S) I D F x π.k s U →
    ∀ p, S.mem p U → π.Le p s → S.mem p Y
  next : ∀ x i s U y, S.mem x N → Stamp_d (S := S) I D F x i s U →
    S.mem y N → Rd_entry_d x y E → ∃ j r V, Stamp_d (S := S) I D F y j r V ∧
      Proceed_d (S := S) π.k π.B π.R π.L i U j r V

variable {π}
variable (hw : S.IsOmega w) (fin : Finite_d (pairing π.z) w N)
    (graft : Grafts π N E I D A) (vl : Values π N E I D F Y)
include hw fin graft vl

theorem advance (m : S.mem x N) (ih : ∀ y, S.mem y N → Rd_entry_d x y E →
    Built π I D A Y F y) : Built π I D A Y F x := by
  intro i s U t p h l z
  rcases vl.level _ _ t.1 with e|e
  · subst i
    exact ⟨p,vl.stop x s U m t p h z,graft.leaf x s m t.1 t.2.1 p l.1 z,π.refl l.1⟩
  obtain ⟨a,k,b,n⟩ := synchronize π hw fin graft vl.target m t.1 (.inr e) l (by
    intro y r u q d f
    obtain ⟨j,r',V,t',w'⟩ := vl.next x i s U y m t r u
    obtain ⟨t'',c,g,y',j'⟩ := w' q ((vl.down _ _ _ _ m t).2.1 _ h _ d.1 f) d
    obtain ⟨q',c',l',z'⟩ := ih _ r u j r' V t' t'' c g y'
    exact ⟨q',c',l',π.trans (vl.target.1 _ c') g.1 d.1 z' j'⟩)
  have ab := π.trans k.1 l.1 (vl.nodes _ _ t.2.1) b z
  obtain ⟨q,j,o,r',u⟩ := graft.join x i s a m t.1 e t.2.1 k ab Y vl.target.1 n
  refine ⟨q,vl.target.2.2 q j ?_,o,π.trans j k.1 l.1 r'.2.1 b⟩
  intro r y l'
  obtain ⟨b',x',y',c,w',f⟩ := u r y l'
  exact ⟨b',x',y',vl.target.2.1 _ w' _ x' f⟩

theorem build (fn : Fn0_d N J I) (top : ∀ i, S.mem i J → π.Valid i) :
    ∀ x, S.mem x N → Built π I D A Y F x := by
  have z := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  obtainₛ H, h := ⟪x ∈ N | ¬ packBuilt_sat_l(k,B,R,L,I,D,A,Y,F,x)⟫
  intro x m
  by_contra no
  obtain ⟨a,i,u,l,f⟩ := highest π.z hw fin fn
    (show S.MemberSubset H N from fun _ e => ((h _).mp e).1) π.ord top
    ⟨x,(h _).mpr ⟨m,no⟩⟩
  obtain ⟨n,t⟩ := (h _).mp u
  apply t
  apply advance hw fin graft vl n
  intro b r e
  obtain ⟨j,_,p⟩ := fn.2.1 b r
  exact by_contra fun q => f b j ((h _).mpr ⟨r,q⟩) p (vl.rise a b i j e l p)

end Packing
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
