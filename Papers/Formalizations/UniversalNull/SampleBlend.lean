import Formalizations.UniversalNull.SampleObligations
import Formalizations.UniversalNull.FiniteState

/-! Mix countably many panels with different trial spaces. Finite
sets of lower bounds generate a proper filter on the fixed space
of tagged states. One internal ultrafilter then gives the state. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
variable {A B R S D V z b F G T x y a d t : M.Domain}

open InfinitaryCombinatorics.Formalizations.UniversalNull.Birth
variable {w U W X Y I J L H K Q P E C i j k l n f g h u v m p q r s : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

open CantorMass
local_alias "prod" => M.IsCartesianProduct pairs
variable {N O M' N' Q' J' I' U' V' L' F' G' E' B' D' : M.Domain}

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate Neighbourhood_d / neighbourhood_m (w A B E F G I W) in M using K₀ :=
  ⟪∃ K X, K ⊆ w ∧ finite_sat_l(w,K) ∧ finite_sat_l(w,X) ∧
    (∀ t ∈ X, ∃ x ∈ A, ∃ k ∈ w, kpair_sat_l(t,x,k)) ∧
    ∀ U ∈ I, meetsRates_sat_l(w,B,E,F,G,K,X,U) → U ∈ W⟫

theoremₛ blend (hw : M.IsOmega w) (sch : Schedule_d pairs w A R z B) :
    ∃ J I L G, Trials_d pairs w J I L ∧ Panel_d pairs A R z J G ∧
      Samples.Positive_d pairs w A z L G := by
  obtain_dep ⟨C,H,E,F,tr,sel,freq⟩ := selector Z hw
  obtain_dep ⟨J,G,all⟩ := copies Z w A R z
  obtainₛ I,trial := ⟪U ∈ 𝒫(J) | finite_sat_l(w,U) ∧ ∃ j, j ∈ U⟫ using pairs
  have space : TrialSpace_d pairs w J I := trial
  obtainₛ L,cut := ⟪W ∈ 𝒫(I) | neighbourhood_sat_l(w,A,B,E,F,G,I,W)⟫ using pairs
  have filt : Trials_d pairs w J I L := by
    refine ⟨fun U h => (space U).mp h,⟨fun W h => ((cut W).mp h).1,?_,?_,?_⟩,?_⟩
    · obtainₛ K,empty := ⟪∅[M]⟫
      have fin := ZF.finite_empty_l pairs zf hw empty
      exact (cut I).mpr ⟨fun _ h => h,K,K,fun i h => (empty i h).elim,fin,fin,
        fun t h => (empty t h).elim,fun _ h _ => h⟩
    · intro U V ul uv vi
      obtain_dep ⟨_,K,X,kw,fk,fx,tag,ok⟩ := (cut U).mp ul
      exact (cut V).mpr ⟨vi,K,X,kw,fk,fx,tag,fun a h m => uv a (ok a h m)⟩
    · intro U V ul vl
      obtain_dep ⟨ui,K,X,kw,fk,fx,tag,ok⟩ := (cut U).mp ul
      obtain_dep ⟨_,N,Y,nw,fn,fy,tag',ok'⟩ := (cut V).mp vl
      obtainₛ D,join := ⟪K ∪ N⟫
      obtainₛ Q,un := ⟪X ∪ Y⟫
      obtainₛ W,meet := ⟪u ∈ U | u ∈ V⟫
      refine ⟨W,(cut W).mpr ⟨fun u h => ui u ((meet u).mp h).1,D,Q,
        fun i h => ((join i).mp h).elim (kw i) (nw i),ZF.finite_union_l pairs zf hw fk fn join,
        ZF.finite_union_l pairs zf hw fx fy un,fun t h => ((un t).mp h).elim (tag t) (tag' t),?_⟩,
        fun u h => ((meet u).mp h).1,fun u h => ((meet u).mp h).2⟩
      intro u h rates
      refine (meet u).mpr ⟨ok u h ?_,ok' u h ?_⟩
      · rintro t ht x k ⟨key,i,hi,a⟩
        exact rates t ((un t).mpr (.inl ht)) x k ⟨key,i,(join i).mpr (.inl hi),a⟩
      rintro t ht x k ⟨key,i,hi,a⟩
      exact rates t ((un t).mpr (.inr ht)) x k ⟨key,i,(join i).mpr (.inr hi),a⟩
    intro W wl
    obtain_dep ⟨_,K,X,kw,fk,fx,_,ok⟩ := (cut W).mp wl
    obtain_dep ⟨U,ui,met⟩ := realize_bounds Z hw sch tr sel all space fk kw fx
    exact ⟨U,ok U ui met⟩
  refine ⟨J,I,L,G,filt,all.1,?_⟩
  intro x hx ne
  obtain_dep ⟨i,hi,k,hk,rate⟩ := assign_bound Z hw sch freq hx ne
  obtain_dep ⟨t,key⟩ := (pairs).total x k
  obtainₛ K,ki := ⟪{i}⟫
  obtainₛ X,xt := ⟪{t}⟫
  obtainₛ W,ww := ⟪U ∈ I | enough_sat_l(G,k,x,U)⟫ using pairs
  have fin {X a} (single : ∀ i, M.mem i X ↔ i = a) : Finite_d pairs w X := by
    obtainₛ D,empty := ⟪∅[M]⟫
    exact ZF.finite_insert_l pairs zf hw (ZF.finite_empty_l pairs zf hw empty) (a := a)
      (fun i => (single i).trans ⟨Or.inr,fun h => h.elim (fun m => (empty i m).elim) id⟩)
  refine ⟨k,hk,W,(cut W).mpr ⟨fun U h => ((ww U).mp h).1,K,X,
    fun j h => ((ki j).mp h).symm ▸ hi,fin ki,fin xt,?_,?_⟩,fun U h => ((ww U).mp h).2⟩
  · exact fun u hu => ⟨x,hx,k,hk,((xt u).mp hu).symm ▸ key⟩
  intro U h rates
  exact (ww U).mpr ⟨h,rates t ((xt t).mpr rfl) x k ⟨key,i,(ki i).mpr rfl,rate⟩⟩


end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
