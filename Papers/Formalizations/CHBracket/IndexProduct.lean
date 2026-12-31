import Formalizations.CHBracket.IndexedBounds
import Formalizations.CHBracket.OrdinalEmbeddings

/-!
# Products of internally indexed families

Use the canonical ordinal pairing in the transitive model.
Its range bound is checked in the ambient model. Neither replacement
in an external list nor a power-set axiom for the source is needed.

Haoxuan Ye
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
namespace TransitiveModel
variable (M : TransitiveModel S)
variable {V X Y F G A B C D E W P R T U H N K L J b i j k x y z a α β γ p q r s t u v : S.Domain}


theorem pair_index (k : S.mem κ M.U) (a : Start_d S κ) :
    ∃ F : M.X.Domain, (∀ p q d, Rd_entry_d p d F → Rd_entry_d q d F → p = q) ∧
      ∀ x y : M.X.Domain, S.mem x.val κ → S.mem y.val κ →
      ∃ i : M.X.Domain, S.mem i.val κ ∧ ∃ p, KPair_d M.X p x y ∧ Rd_entry_d p i F := by
  have z := ZFC.models_zf_l M.z
  have b := ZFCMinus.models_kp_l M.theory
  let c : M.X.Domain := ⟨_,k⟩
  have h := (M.ordinal c).mpr (cardinal (ZF.modelsKP z) a).1
  obtain ⟨X,Y,F,t,u⟩ := oc_admissible_square_l z b M.separation M.val
    (fun _ _ => Subtype.ext) M.full h
  let ρ : Env M.X 4 := ⟨![c,X,Y,F],fun _ => c⟩
  have v : Oc_square_d κ X.val Y.val F.val :=
    (oc_square_sat_l (ZF.modelsKP z) (image_env_l M.val ρ) (.bound 0) (.bound 1) (.bound 2)
      (.bound 3)).mp ((M.delta (oc_square_delta_l ..) ρ).mp ((oc_square_sat_l b ρ
        (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr t))
  refine ⟨F,u.1.2,fun x y m n => ?_⟩
  obtain ⟨p,d,e⟩ := t.2.1.2 x m y n
  obtain ⟨i,j,w⟩ := u.1.1.2.2 p d
  exact ⟨_,square_initial z a v _ j,p,e,w⟩

def Listed (κ : S.Domain) (P : S.Domain → Prop) :=
  ∃ X F, M.Indexed κ X F ∧ ∀ x, P x → S.mem x X

theorem endpoints (m : S.mem F M.U) (e : Rd_entry_d i y F) :
    S.mem i M.U ∧ S.mem y M.U := by
  obtain ⟨_,⟨_,t,_,u,v⟩,a⟩ := e
  have n := M.down (M.down m a) ((v t).mpr (.inr rfl))
  exact ⟨M.down n ((u _).mpr (.inl rfl)),M.down n ((u _).mpr (.inr rfl))⟩

theorem list_self (k : S.mem κ M.U) : M.Listed κ (fun i => S.mem i κ) := by
  let c : M.X.Domain := ⟨_,k⟩
  have b := ZFCMinus.models_kp_l M.theory
  have sep : Sep_schema_d M.X := M.separation
  obtain ⟨P,p⟩ := KP.kprod_exists_l b c c
  obtainₛ F,f := ⟪z ∈ P | ∃ i j, kpair0_sat_l(z,i,j) ∧ i = j⟫ via sep
  have table : Table c c F (fun i j => i = j) := cut_table b p f
  refine ⟨κ,F.val,⟨k,F.property,?_,?_⟩,fun _ => id⟩
  · intro i a x y e g
    have eq z (l : Rd_entry_d i z F.val) : i = z := by
      let v : M.X.Domain := ⟨i,M.down k a⟩
      let w : M.X.Domain := ⟨z,(M.endpoints F.property l).2⟩
      exact congrArg Subtype.val ((table.2 v w).mp ((M.entry v w F).mpr l)).2.2
    exact (eq x e).symm.trans (eq y g)
  intro i a
  let v : M.X.Domain := ⟨_,M.down k a⟩
  exact ⟨i,a,(M.entry v v F).mp ((table.2 _ _).mpr ⟨a,a,rfl⟩)⟩


def Coupled (P Q : S.Domain → Prop) (z : S.Domain) :=
  ∃ x, P x ∧ ∃ y, Q y ∧ KPair_d S z x y

namespace Listed
variable {M : TransitiveModel S} {P Q : S.Domain → Prop}

theorem mono (h : M.Listed κ P) (s : ∀ x, Q x → P x) : M.Listed κ Q := by
  obtain ⟨X,F,t,b⟩ := h
  exact ⟨X,F,t,fun _ m => b _ (s _ m)⟩

theorem product (h : M.Listed κ P) (j : M.Listed κ Q)
    (k : S.mem κ M.U) (a : Start_d S κ) : M.Listed κ (Coupled P Q) := by
  obtain ⟨X,F,t,s⟩ := h
  obtain ⟨Y,G,u,r⟩ := j
  obtain ⟨U,l,v⟩ := M.rectangle t.set u.set
  obtain ⟨H,inj,code⟩ := M.pair_index k a
  have b := ZFCMinus.models_kp_l M.theory
  have sep : Sep_schema_d M.X := M.separation
  let c : M.X.Domain := ⟨_,k⟩
  let d : M.X.Domain := ⟨_,l⟩
  let f : M.X.Domain := ⟨_,t.codes⟩
  let g : M.X.Domain := ⟨_,u.codes⟩
  obtain ⟨B,p⟩ := KP.kprod_exists_l b c d
  obtainₛ R, e := ⟪w ∈ B | ∃ m z, kpair0_sat_l(w,m,z) ∧
    ∃ i ∈ c, ∃ j ∈ c, ∃ q x y, kpair0_sat_l(q,i,j) ∧ rd_entry0_sat_l(q,m,H) ∧
      kpair0_sat_l(z,x,y) ∧ rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(j,y,g)⟫ via sep
  have o := cut_table b p e
  refine ⟨U,R.val,⟨l,R.property,?_,?_⟩,?_⟩
  · intro m _ z w l₁ l₂
    let m' : M.X.Domain := ⟨_,(M.endpoints R.property l₁).1⟩
    let z' : M.X.Domain := ⟨_,(M.endpoints R.property l₁).2⟩
    let w' : M.X.Domain := ⟨_,(M.endpoints R.property l₂).2⟩
    obtain ⟨_,_,i,x,j,y,q,o₁,o₂,qq,mm,zz,oo,nn⟩ :=
      (o.2 m' z').mp ((M.entry m' z' R).mpr l₁)
    obtain ⟨_,_,i',_,j',_,q',o₁',o₂',qq',mm',ww,oo',nn'⟩ :=
      (o.2 m' w').mp ((M.entry m' w' R).mpr l₂)
    obtain rfl := inj _ _ _ mm mm'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ qq qq'
    have ex := t.unique _ x _ _ ((M.entry _ _ _).mp oo) ((M.entry _ _ _).mp oo')
    have ey := u.unique _ y _ _ ((M.entry _ _ _).mp nn) ((M.entry _ _ _).mp nn')
    exact kpair_unique_l S M.z.1 (image_kpair_l M.val M.full zz)
      (by change KPair_d S w o₁.val o₂.val; rw [ex,ey]; exact image_kpair_l M.val M.full ww)
  · intro z m
    obtain ⟨x,hx,y,hy,w⟩ := (v _).mp m
    obtain ⟨i,hi,ei⟩ := t.total _ hx
    obtain ⟨j,hj,ej⟩ := u.total _ hy
    let i' : M.X.Domain := ⟨_,M.down k hi⟩
    let j' : M.X.Domain := ⟨_,M.down k hj⟩
    let x' : M.X.Domain := ⟨_,M.down t.set hx⟩
    let y' : M.X.Domain := ⟨_,M.down u.set hy⟩
    obtain ⟨n,mn,q,qp,ne⟩ := code i' j' hi hj
    obtain ⟨z',zp⟩ := (kp_pair_l b).total x' y'
    have eq : z = z'.val := kpair_unique_l _ M.z.1 w (image_kpair_l M.val M.full zp)
    subst z
    exact ⟨_,mn,(M.entry n z' R).mp ((o.2 _ _).mpr
      ⟨mn,m,i',hi,j',hj,q,x',y',qp,ne,zp,(M.entry i' x' f).mpr ei,
        (M.entry j' y' g).mpr ej⟩)⟩
  rintro z ⟨x,hx,y,hy,w⟩
  exact (v _).mpr ⟨_,s _ hx,_,r _ hy,w⟩

end Listed

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
