import Formalizations.CHBracket.FactorWeaken

/-!
# Protection under prefix replacement and binary covers

Changing only the earlier part preserves every grade. Conversely,
protection may be verified on two refinements when the projections
of these refinements cover the stronger prefix.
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

theorem replace_prefix (sacks : J₀.SacksFiber) (f : J₀.Cell x s p)
    (hy : S.mem y B) (yx : Entry_d S y x R) :
    ∃ q, J₀.Cell y s q ∧ J₀.Guard m p q ∧ Entry_d S q y V ∧
      ∀ r, S.mem r D → Entry_d S r p V → Entry_d S r y V → Entry_d S r q V := by
  obtain ⟨q,j⟩ := row_append_exists_l S (ZF.modelsKP baseZF) γ J₀.t y s
  have l := row_append_splice_l J₀.z.1 (KP.mem_irrefl_d (ZF.modelsKP baseZF) γ)
    (J₀.start.rows _ f.pre) f.app j
  obtain ⟨hq,qp,qy⟩ := J₀.link.splice _ _ _ _ f.row f.cut hy yx l
  have g : J₀.Cell y s q := ⟨hy,hq,j⟩
  exact ⟨q,g,J₀.guard_of_eq sacks f g qp (fun _ _ _ _ _ va vb => qval_unique_l va vb),
    qy,fun _ => J₀.link.splice_glb _ _ _ _ _ f.row f.cut hy yx l⟩

set_predicate Either_d / gradeEither_m (R a b p) in S :=
  ⟪entry_sat_l(p,a,R) ∨ entry_sat_l(p,b,R)⟫

def Covers (B R a b y) := ∀ w, S.mem w B → Entry_d S w y R →
  ∃ v, S.mem v B ∧ Entry_d S v w R ∧ (Entry_d S v a R ∨ Entry_d S v b R)

include J₀ in
theorem covered (ha : S.mem a B) (hb : S.mem b B) (l : Covers (S := S) B R a b y)
    (gen : Generic_d S B R B U₀) (gy : U₀ y) : U₀ a ∨ U₀ b := by
  let ρ := (((Definable.nilEnv B).push R).push a).push b
  let ψ : UnarySchema 3 := {
    code := closedₛ gradeEither_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have defn : Defined_d S (Either_d (S := S) R a b) :=
    ⟨3,ψ,ρ,fun p => readₛ gradeEither_sat_l J₀.z.1 (ρ.push p)
      (.bound 3) (.bound 2) (.bound 1) .newest⟩
  have dense : Dense_d S B R B (Either_d (S := S) R a b) y := by
    rintro w ⟨hw,_,wy⟩
    obtain ⟨v,hv,vw,e⟩ := l w hw wy
    exact ⟨v,⟨hv,J₀.nonzero hv,vw⟩,e⟩
  obtain ⟨v,gv,e⟩ := generic_pick_l baseZF gen defn gy dense
  exact Or.imp (gen.upward _ _ gv ha) (gen.upward _ _ gv hb) e

theorem enlarge (sacks : J₀.SacksFiber) (f : J₀.Cell x s p) (g : J₀.Cell y t q)
    (h : J₀.Cell a u r) (d : J₀.Guard m p r) (rq : Entry_d S r q V) (qp : Entry_d S q p V)
    (gen : Generic_d S B R B U₀) (ga : U₀ a)
    {c e : (Ext).Domain} (vs : Qval_d S B R B U₀ s c) (vt : Qval_d S B R B U₀ t e) :
    Retain_d (pairing (ez gen)) (J₀.lift gen m) c e := by
  have gy := gen.upward _ _ ga g.pre ((h.order g).mp rq).1
  have gx := gen.upward _ _ gy f.pre ((g.order f).mp qp).1
  obtain ⟨Q',T',vQ,vT⟩ := J₀.fiber_names U₀
  obtain ⟨w,X,L,hw,o⟩ := sacks _ gen _ _ vQ vT
  have fp := ((o.cond _).mp (f.member gen gx vQ vs)).1
  obtain ⟨j,vu⟩ := name_value_l (R := R) (z := B) (U := U₀) h.name
  have l := (retain_at (ez gen) hw fp).mp
    (((J₀.guard_iff f h).mp d).2 _ gen ga _ _ vs vu)
  have je := ((o.edge _ _).mp (h.le g rq gen ga vT vu vt)).2.2
  exact ⟨w,X,hw,fp.1,((o.edge _ _).mp (g.le f qp gen gy vT vt vs)).2.2,
    fun i hi k => grow je (l.2 _ hi k)⟩

theorem guard_cover (sacks : J₀.SacksFiber) (g : J₀.Cell y t q)
    (h : J₀.Cell a u r) (k : J₀.Cell b v z)
    (l : Covers (S := S) B R a b y) (d : J₀.Guard m p r) (e : J₀.Guard m p z)
    (rq : Entry_d S r q V) (zq : Entry_d S z q V) (qp : Entry_d S q p V) :
    J₀.Guard m p q := by
  obtain ⟨x,s,f⟩ := J₀.read d.1
  refine (J₀.guard_iff f g).mpr ⟨qp,?_⟩
  intro U gen gy c j vs vt
  rcases J₀.covered h.pre k.pre l gen gy with ga|gb
  · exact J₀.enlarge sacks f g h d rq qp gen ga vs vt
  exact J₀.enlarge sacks f g k e zq qp gen gb vs vt

end Transition
end Blend
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
