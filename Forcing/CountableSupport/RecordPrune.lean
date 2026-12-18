import RecordIntervals

/-! Capturing late record values in a single member of the section. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace GroupwiseTrees
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics
open Characteristics.Groupwise
variable {w A T B R S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}

variable (M : Structure.{u}) in
set_predicate Caught_d / caught_m (w L q) in M :=
  ⟪∃ Y ∈ L, ∃ n ∈ w, ∀ t ∈ q, safe_sat_l(w,Y,n,t)⟫

/-- Retain the downward closure of safe splitting nodes. The
intermediate digits on a Miller segment need not lie in Y.
Only its strict record values must be controlled. -/
theoremₛ prune (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S)
    (hp : M.mem p A) (hit : Answers M w L) :
    ∃ q, M.mem q A ∧ Entry_d M q p T ∧ Caught_d M w L q := by
  obtain_dep ⟨Y,hy,choose⟩ := select Z hw pos hp hit
  have tr := tree Z pos hp
  obtain_dep ⟨o,ho,emp⟩ := tr.2.1
  obtain_dep ⟨r,hr,orr,rs⟩ := tr.2.2 o ho
  obtain_dep ⟨n,hn,bd⟩ := BaireCategory.word_bound Z hw pos.miller.1 (tr.1.1 r hr)
  have init : Safe_d M w Y n r := by
    rintro x _ ⟨i,_,ix,_⟩ out
    exact (out (bd i x ix)).elim
  obtainₛ q,mem := ⟪t ∈ p | ∃ s ∈ p, t ⊆ s ∧ Miller.split_sat_l(w,p,s) ∧
    safe_sat_l(w,Y,n,s)⟫ using pairs
  have sub : M.MemberSubset q p := fun t ht => ((mem t).mp ht).1
  have safe t (ht : M.mem t q) : Safe_d M w Y n t := by
    obtain_dep ⟨_,s,_,ts,_,ok⟩ := (mem t).mp ht
    exact safe_prefix ts ok
  have keep t (ht : M.mem t q) (split : Miller.Split_d pairs w p t) :
      Miller.Split_d pairs w q t := by
    intro k hk
    obtain_dep ⟨a,b,ka,⟨m,hm,am,u,hu,app,v,hv,uv,vs,low⟩,into⟩ :=
      choose t (sub t ht) split k hk
    have ok := extend Z hw pos.miller.1 (safe t ht) app (tr.1.1 v hv) uv low am into
    exact ⟨m,hm,((hw.isOrdinal kp).mem hm).transitive a am k ka,
      u,(mem u).mpr ⟨hu,v,hv,uv,vs,ok⟩,app⟩
  have mq : M.mem q B := by
    apply (pos.miller.2.1 q).mpr
    refine ⟨⟨Miller.go sub tr.1.1,?_⟩,⟨o,(mem o).mpr ⟨ho,r,hr,orr,rs,init⟩,emp⟩,?_⟩
    · intro t ht x hx xt
      obtain_dep ⟨tp,s,hs,ts,split,ok⟩ := (mem t).mp ht
      exact (mem x).mpr ⟨tr.1.2 t tp x hx xt,s,hs,Miller.go xt ts,split,ok⟩
    intro t ht
    obtain_dep ⟨_,s,hs,ts,split,ok⟩ := (mem t).mp ht
    have sq := (mem s).mpr ⟨hs,s,hs,fun _ h => h,split,ok⟩
    exact ⟨s,sq,ts,keep s sq split⟩
  have hq := pos.prune p q hp mq sub keep
  exact ⟨q,hq,(pos.edge q p).mpr ⟨hq,hp,sub⟩,Y,hy,n,hn,safe⟩

theoremₛ catch_dense (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S)
    {G : M.Domain → Prop} (gen : Generic_d M A T A G) (hit : Answers M w L) :
    ∃ q, G q ∧ Caught_d M w L q := by
  let ρ := ((Definable.nilEnv w).push w).push L
  let φ : UnarySchema 2 := { code := closedₛ caught_m (.bound 2) (.bound 1) .newest }
  have read q : φ.denote ρ q ↔ Caught_d M w L q :=
    readₛ caught_sat_l M Z.1 (ρ.push q) (.bound 2) (.bound 1) .newest
  suffices ∃ q, G q ∧ φ.denote ρ q by
    obtain_dep ⟨q,hq,ok⟩ := this
    exact ⟨q,hq,(read q).mp ok⟩
  apply Mathias.meet Z gen φ ρ
  intro p hp
  obtain_dep ⟨q,hq,qp,ok⟩ := prune Z hw pos hp hit
  exact ⟨q,hq,qp,(read q).mpr ok⟩

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport
