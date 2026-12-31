import Formalizations.CHBracket.OrdinalSupports
import Formalizations.CHBracket.RelativeSupply

/-!
# Absoluteness for the three transitive models

The only unbounded quantifier in the support certificate ranges over
sequences. The closure hypothesis is used precisely to recover those
sequences. This works in an arbitrary ambient structure.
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

structure TransitiveModel (S : Structure.{1}) where
  z : S.Models ZFC
  U : S.Domain
  ne : ∃ x, S.mem x U
  tr : S.TransitiveSet U
  theory : (part S U ne).Models ZFCMinus

namespace TransitiveModel
variable (M : TransitiveModel S)
abbrev X := part S M.U M.ne
abbrev ext : Extensional M.X := (ZFCMinus.models_kp_l M.theory).1
abbrev val (x : M.X.Domain) : S.Domain := x.val
abbrev down {x y} (h : S.mem x M.U) (t : S.mem y x) := M.tr _ h _ t

theorem full (x : M.X.Domain) (y : S.Domain) :
    S.mem y (M.val x) ↔ ∃ z : M.X.Domain, M.X.mem z x ∧ M.val z = y :=
  ⟨fun m => ⟨⟨_,M.down x.property m⟩,m,rfl⟩,fun ⟨_,m,e⟩ => e ▸ m⟩

theorem delta {n} {φ : Formula 1 n} (h : φ.IsDelta0) (ρ : Env M.X n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l M.val ρ) φ :=
  delta0_image_l M.val (fun _ _ h => Subtype.ext h) M.full h ρ

theorem entry (p q R : M.X.Domain) : Rd_entry_d p q R ↔ Rd_entry_d p.val q.val R.val := by
  let ρ : Env M.X 3 := ⟨![p,q,R],fun _ => p⟩
  exact (rd_entry0_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((M.delta (rd_entry0_delta_l ..) ρ).trans (rd_entry0_sat_l M.z.1 _ _ _ _))

theorem graph (w k f : M.X.Domain) : Fn0_d w k f ↔ Fn0_d w.val k.val f.val := by
  let ρ : Env M.X 3 := ⟨![w,k,f],fun _ => w⟩
  exact (fn0_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((M.delta (fn0_delta_l ..) ρ).trans (fn0_sat_l M.z.1 _ _ _ _))

theorem bound (w i f a : M.X.Domain) :
    Bound_d (S := M.X) w i f a ↔ Bound_d (S := S) w.val i.val f.val a.val := by
  let ρ : Env M.X 4 := ⟨![w,i,f,a],fun _ => w⟩
  exact (bound_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((M.delta (bound_delta ..) ρ).trans (bound_sat_l M.z.1 _ _ _ _ _))

theorem laws (k B R L : M.X.Domain) :
    Laws_d (S := M.X) k B R L ↔ Laws_d (S := S) k.val B.val R.val L.val := by
  let ρ : Env M.X 4 := ⟨![k,B,R,L],fun _ => k⟩
  exact (laws_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((M.delta (laws_delta ..) ρ).trans (laws_sat_l M.z.1 _ _ _ _ _))

theorem project (B R L i p a : M.X.Domain) :
    Project_d (S := M.X) B R L i p a ↔ Project_d (S := S) B.val R.val L.val i.val p.val a.val := by
  let ρ : Env M.X 6 := ⟨![B,R,L,i,p,a],fun _ => B⟩
  exact (project_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((M.delta (project_delta ..) ρ).trans (project_sat_l M.z.1 _ _ _ _ _ _ _))

theorem meet (B R p q a : M.X.Domain) :
    Meet_d (S := M.X) B R p q a ↔ Meet_d (S := S) B.val R.val p.val q.val a.val := by
  let ρ : Env M.X 5 := ⟨![B,R,p,q,a],fun _ => B⟩
  exact (meet_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((M.delta (meet_delta ..) ρ).trans (meet_sat_l M.z.1 _ _ _ _ _ _))

theorem get_graph {w k : M.X.Domain} (closed : OmegaClosed_d (S := S) M.U w.val)
    {f} (g : Fn0_d w.val k.val f) : S.mem f M.U :=
  closed _ (sequence g).1 (fun x h y e => M.down k.property ((sequence g).2 x h y e))

theorem height (w k : M.X.Domain) (closed : OmegaClosed_d (S := S) M.U w.val) :
    Tall_d (S := M.X) w k ↔ Tall_d (S := S) w.val k.val := by
  constructor
  · intro h f g
    let F : M.X.Domain := ⟨_,M.get_graph (k := k) (w := w) closed g⟩
    obtain ⟨a,t,u⟩ := h F ((M.graph _ _ F).mpr g)
    exact ⟨_,t,(M.bound _ _ _ a).mp u⟩
  intro h f g
  obtain ⟨a,t,u⟩ := h _ ((M.graph _ _ _).mp g)
  let A : M.X.Domain := ⟨_,M.down k.property t⟩
  exact ⟨A,t,(M.bound _ _ _ A).mpr u⟩

theorem support (w k B L : M.X.Domain) (closed : OmegaClosed_d (S := S) M.U w.val) :
    Support_d (S := M.X) w k B L ↔ Support_d (S := S) w.val k.val B.val L.val := by
  constructor
  · intro h i l z m p t g
    let I : M.X.Domain := ⟨_,M.down k.property l⟩
    let P : M.X.Domain := ⟨_,M.down B.property t⟩
    obtain ⟨f,r,b⟩ := h I l ⟨z,M.down I.property m⟩ m P t ((M.entry I P L).mpr g)
    refine ⟨_,(M.graph _ _ _).mp r,fun a u d => ?_⟩
    let A : M.X.Domain := ⟨_,M.down I.property u⟩
    exact (M.entry A P L).mp (b A u ((M.bound _ _ _ A).mpr d))
  intro h i l z m p t g
  obtain ⟨f,r,b⟩ := h i.val l z.val m p.val t ((M.entry _ _ _).mp g)
  let F : M.X.Domain := ⟨_,M.get_graph (w := w) (k := i) closed r⟩
  exact ⟨F,(M.graph _ _ _).mpr r,fun a u d =>
    (M.entry _ _ _).mpr (b _ u ((M.bound _ _ _ _).mp d))⟩

end TransitiveModel
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
