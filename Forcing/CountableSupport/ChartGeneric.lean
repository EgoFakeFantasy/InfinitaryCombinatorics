import ChartValue
import SuccessorOver

/-! Exact recovery of the successor filter by YesMetaZFC two-step factorization. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- Decompose a generic in the chosen presentation. The test for
membership in the original filter is an equivalence, also when the
last coordinate is top and disappears from the row code. -/
theorem recover_rows_with_cut (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (O : Cond_order_d M D V D) (nt : Name_d M B T)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
    {G} (gen : Generic_d M D V D G) :
    ∃ U, Generic_d M B R B U ∧ (Row_link_d pairs α B R D V → U = fun p => M.mem p B ∧ G p) ∧
      let E := extension_l M zf B R B U
      ∃ (Q J : E.Domain) (H : E.Domain → Prop),
        Qval_d M B R B U A Q ∧ Qval_d M B R B U T J ∧ Generic_d E Q J Q H ∧
        ∀ d a s, M.mem d D → M.mem a B → Row_append_d M α t a s d →
          (G d ↔ U a ∧ ∃ v, Qval_d M B R B U s v ∧ H v) := by
  obtain_dep ⟨P,bij,edge,ord⟩ := row_repr_map_l zf two row.rows repr
  have L' := row_repr_order_l zf two row.rows repr O
  have pull := repr_generic Z L' O bij ord gen
  let U := First_generic_d M B R (Pull_generic_d M P G)
  let E := extension_l M zf B R B U
  obtain_dep ⟨g,Q,J,K,va,vt,rel,_,h,_⟩ := two_step_factors_l row.order zf two L' nt pre pull
  have same (x y : E.Domain) (hx : x ∈ Q) (hy : y ∈ Q) :
      Entry_d E x y K ↔ Entry_d E x y J :=
    ⟨fun t => ((rel x y).mp t).2.2,fun t => (rel x y).mpr ⟨hx,hy,t⟩⟩
  let H := Second_generic_d M zf B R B U (Pull_generic_d M P G) Q J
  refine ⟨U,g,fun link => first_eq Z row.order link two bij edge gen,Q,J,H,va,vt,(generic_order_l same H).mp h,?_⟩
  intro d a s hd ha app
  obtain_dep ⟨_,_,x,hx,key⟩ := row_repr_decode_l zf row two repr hd ha app
  have xd := (edge x d).mpr ⟨hx,a,s,key,app⟩
  have iff' := two_step_recover_l row.order zf two L' pull va vt x
  constructor
  · intro gd
    obtain_dep ⟨_,a',s',v,key',ga,vs,hv⟩ := iff'.mp ⟨d,xd,gd⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
    exact ⟨ga,v,vs,hv⟩
  rintro ⟨ga,v,vs,hv⟩
  obtain_dep ⟨d',xd',gd⟩ := iff'.mpr ⟨hx,a,s,v,key,ga,vs,hv⟩
  have eq := bij.1.1.1.2 x d d' xd xd'
  exact eq.symm ▸ gd

theorem recover_rows (row : Row_stage_d M α B R b)
    (two : Two_step_d M B R B b A T L C S) (repr : Row_repr_d M α t C S D V)
    (O : Cond_order_d M D V D) (nt : Name_d M B T)
    (pre : Forces_d M B R B (preord_m .newest (.bound 1)) (ord_env_l M A T) b)
    {G} (gen : Generic_d M D V D G) :
    ∃ U, Generic_d M B R B U ∧
      let E := extension_l M zf B R B U
      ∃ (Q J : E.Domain) (H : E.Domain → Prop),
        Qval_d M B R B U A Q ∧ Qval_d M B R B U T J ∧ Generic_d E Q J Q H ∧
        ∀ d a s, M.mem d D → M.mem a B → Row_append_d M α t a s d →
          (G d ↔ U a ∧ ∃ v, Qval_d M B R B U s v ∧ H v) := by
  obtain_dep ⟨U,g,_,rest⟩ := recover_rows_with_cut Z row two repr O nt pre gen
  exact ⟨U,g,rest⟩

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
