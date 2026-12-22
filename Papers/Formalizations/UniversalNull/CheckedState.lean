import Formalizations.UniversalNull.StateTruth
import Formalizations.UniversalNull.Fixed
import NiceNames

/-! Transport only the finitary operations into a generic extension. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.Formalizations.UniversalNull.Insertion
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

variable {N : Structure.{u}} (L : N.Models ZFC) (j : M.Domain → N.Domain)
  (inj : Function.Injective j) (full : ∀ q v, N.mem v (j q) ↔ ∃ x, M.mem x q ∧ j x = v)
local_alias "target" => kpair_interpretation_l N (And.left L) (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l L)))
local_alias "edge" => image_entry_iff_l j inj full (KP.exists_pair (ZF.modelsKP zf)) L.1
local_alias "member" => image_member_l j inj full
include inj full

theoremₛ checked_meet (m : BooleanZF.Meet_d pairs A R x y d) :
    BooleanZF.Meet_d target (j A) (j R) (j x) (j y) (j d) := by
  refine ⟨(member).mpr m.1,?_⟩
  intro v hv
  obtain_dep ⟨q,hq,rfl⟩ := (full A v).mp hv
  exact (edge q d R).symm.trans ((m.2 q hq).trans (and_congr (edge q x R) (edge q y R)))

theoremₛ checked_imp_finite (alg : BooleanZF.Boolean_d pairs A R z) (hx : M.mem x A)
    (n : BooleanZF.Imp_d pairs A R x z y) :
    BooleanZF.Imp_d target (j A) (j R) (j x) (j z) (j y) := by
  refine ⟨(member).mpr n.1,?_⟩
  intro v hv
  obtain_dep ⟨q,hq,rfl⟩ := (full A v).mp hv
  obtain_dep ⟨d,m⟩ := alg.meet q x hq hx
  have jd := checked_meet Z L j inj full m
  refine (edge q y R).symm.trans (((n.adjoint_l pairs alg.order hq m).trans (edge d z R)).trans ?_)
  refine ⟨?_,fun h => h (j d) jd⟩
  intro dz r hr
  obtain_dep ⟨u,hu,rfl⟩ := (full A r).mp hr.1
  have ud := (edge u d R).mpr ((jd.2 (j u) hr.1).mpr ((hr.2 (j u) hr.1).mp
    ((edge u u R).mp (alg.order.refl u hu))))
  exact (edge u z R).mp (alg.order.trans u d z hu m.1 alg.bot_mem ud ((edge d z R).mpr dz))

theoremₛ checked_algebra_finite (alg : BooleanZF.Boolean_d pairs A R z) :
    Algebra_d target (j A) (j R) (j z) := by
  refine ⟨?_,?_,?_,(member).mpr alg.bot_mem,?_,?_,?_⟩
  · intro a ha
    obtain_dep ⟨i,hi,rfl⟩ := (full A a).mp ha
    exact (edge i i R).mp (alg.order.refl i hi)
  · intro a ha b hb c hc
    obtain_dep ⟨i,hi,rfl⟩ := (full A a).mp ha
    obtain_dep ⟨k,hk,rfl⟩ := (full A b).mp hb
    obtain_dep ⟨l,hl,rfl⟩ := (full A c).mp hc
    exact fun ik kl => (edge i l R).mp (alg.order.trans i k l hi hk hl
      ((edge i k R).mpr ik) ((edge k l R).mpr kl))
  · intro a ha b hb
    obtain_dep ⟨i,hi,rfl⟩ := (full A a).mp ha
    obtain_dep ⟨k,hk,rfl⟩ := (full A b).mp hb
    exact fun ik ki => congrArg j (alg.order.antisymm i k hi hk
      ((edge i k R).mpr ik) ((edge k i R).mpr ki))
  · intro a ha
    obtain_dep ⟨i,hi,rfl⟩ := (full A a).mp ha
    exact (edge z i R).mp (alg.bot_le i hi)
  · intro a ha b hb
    obtain_dep ⟨i,hi,rfl⟩ := (full A a).mp ha
    obtain_dep ⟨k,hk,rfl⟩ := (full A b).mp hb
    obtain_dep ⟨m,meet⟩ := alg.meet i k hi hk
    exact ⟨j m,checked_meet Z L j inj full meet⟩
  intro a ha
  obtain_dep ⟨i,hi,rfl⟩ := (full A a).mp ha
  obtain_dep ⟨n,neg⟩ := alg.imp i z hi alg.bot_mem
  exact ⟨j n,checked_imp_finite Z L j inj full alg hi neg⟩

theoremₛ checked_imp (alg : BooleanZF.Cba_d pairs A R z) (hx : M.mem x A)
    (n : BooleanZF.Imp_d pairs A R x z y) :
    BooleanZF.Imp_d target (j A) (j R) (j x) (j z) (j y) :=
  checked_imp_finite Z L j inj full alg.toBoolean_d hx n

theoremₛ checked_algebra (alg : BooleanZF.Cba_d pairs A R z) :
    Algebra_d target (j A) (j R) (j z) :=
  checked_algebra_finite Z L j inj full alg.toBoolean_d

end InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
