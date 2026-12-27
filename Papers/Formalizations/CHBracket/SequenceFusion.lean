import Formalizations.CHBracket.SequenceBound

/-!
# Fusion in a Sacks row and closure in a collapse row

Both witnesses have the specified earlier part. For a Sacks step
the witness retains every grade that was stable after any entry.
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

variable {κ X Y A B R C Q : S.Domain}
namespace Blend
variable {α β γ δ η i j a b c d e f g k m n p q r s t u v w x y z
  D V W F G L H N J K T U O E : S.Domain}
open CountableModels.SetForcing
namespace Transition
variable (J₀ : Transition S γ B R D V)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l J₀.z))
local notation "baseZF" => ZFC.models_zf_l J₀.z
variable {U₀ : S.Domain → Prop}
local notation "Ext" => J₀.extension U₀
open Protected
variable {a' b' c' d' e' f' g' s' t' p' q' r' x' y' z' : S.Domain}
local notation "ez" => preserves_zfc_l J₀.start.order J₀.z
variable {Q₀ T₀ F₀ : (J₀.extension U₀).Domain}
variable {gen : Generic_d S B R B U₀}

theorem sacks_bound (sacks : J₀.SacksFiber) (hw : S.IsOmega w)
    (l : J₀.BelowRows w F y) (stable : J₀.Stable w F) :
    ∃ r, S.mem r D ∧ S.IsRestrictionOf I y r γ ∧
      (∀ i p, Entry_d S i p F → Entry_d S r p V) ∧
      ∀ i p m, Entry_d S i p F → J₀.Stays F i m p → J₀.Guard m p r := by
  obtain ⟨φ,defn⟩ := Intersection_formula
  obtain ⟨u,r,g,below,ok⟩ := J₀.simultaneous defn l (fun _ _ _ _ _ a => a.1) (by
    intro U gen gy Q' T' F₀ vQ vT f
    obtain ⟨a,ha,e,_⟩ := f.fuse J₀ l gy hw sacks stable vQ vT
    obtain ⟨W,X,L,_,o⟩ := sacks U gen _ _ vQ vT
    have h := f.sequence l gy vQ
    exact ⟨a,ha,⟨ha,rfl,fun i p ip => (o.edge _ _).mpr
      ⟨ha,h.output_mem_of_pairMember ip,fun z m => (e _).mp m i p ip⟩⟩,e⟩)
  refine ⟨r,g.row,g.cut,below,?_⟩
  intro i p m ip stays
  obtain ⟨x,s,f⟩ := J₀.read (l.fn.output_mem_of_pairMember ip)
  refine (J₀.guard_iff f g).mpr ⟨below _ _ ip,?_⟩
  intro U gen gy b a vs vu
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U
  obtain ⟨F₀,k,_,eq⟩ := ok U gen gy _ _ _ vQ vT vu
  obtain ⟨a',_,e,live⟩ := k.fuse J₀ l gy hw sacks stable vQ vT
  have id' := (ez gen).1.eq_of_same_members a' a (fun z => (e z).trans (eq z).symm)
  exact id' ▸ live _ _ _ _ ip f _ vs _ stays

def ClosedFiber (w : S.Domain) :=
  ∀ U, ∀ gen : Generic_d S B R B U, ∀ Q' T',
    Qval_d S B R B U J₀.A Q' → Qval_d S B R B U J₀.T T' →
      YesMetaZFC.Model.Forcing.Internal.Closed_d (pairing (ez gen)) Q' T' Q' (J₀.lift gen w)

theorem closed_bound (closed : J₀.ClosedFiber w) (l : J₀.BelowRows w F y) :
    ∃ r, S.mem r D ∧ S.IsRestrictionOf I y r γ ∧
      ∀ i p, Entry_d S i p F → Entry_d S r p V := by
  obtain ⟨φ,defn⟩ := Bounded_formula
  obtain ⟨u,r,g,below,_⟩ := J₀.simultaneous defn l (fun _ _ _ _ _ a => a) (by
    intro U gen gy Q' T' F₀ vQ vT f
    obtain ⟨a,h,_,k⟩ := closed U gen _ _ vQ vT F₀ (f.chain l gy vQ vT)
    exact ⟨a,h,h,rfl,k⟩)
  exact ⟨r,g.row,g.cut,below⟩

end Transition

theorem collapse_transition {P : Run S κ} (count : Enumerated S)
    (d : P.Row γ B R) (h : P.Row δ D V) (succ : S.SuccessorOf δ γ)
    (step : Row_coll_d (pairing P.z) P.ω P.X Y γ B R P.b D V) :
    ∃ J₀ : Transition S γ B R D V, J₀.ClosedFiber P.ω := by
  obtain ⟨w,x,y,A,T,t,cw,cx,cy,raw,W,C,H,pool,two,code⟩ := step
  have link := P.linked d h (fun i hi => (succ i).mpr (.inl hi))
  let J₀ : Transition S γ B R D V := ⟨P.z,count,P.b,A,T,t,W,C,H,(P.stable d).1,
    (P.stable h).1.order,link,raw.1.2.1,pool,two,code⟩
  refine ⟨J₀,?_⟩
  intro U gen Q' T' vQ vT
  obtain ⟨e,m⟩ := P.ground d gen
  have l := P.collapse_value d gen m cw cx cy raw vQ vT
  have eq : J₀.lift gen P.ω = e P.ω :=
    qval_unique_l (J₀.checked gen cw) (m.checks _ _ cw)
  rw [eq]
  exact coll_spec_closed_l m.zfc m.nat l

end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
