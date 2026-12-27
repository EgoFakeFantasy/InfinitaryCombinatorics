import Formalizations.MeetingMADNegativeInner.NativeTraceTokenInjection

namespace Formalizations.MeetingMADNegativeInner
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport

universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

/-- The dyadic summable source admits arbitrarily small actual open
tail covers of its binary prefix limsup. Compactness bounds the hit
levels, and a literal finite injection pays the measure bound. -/
theorem trace_small_open_tail {w K W P J X k : M.Domain}
    (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (grid : DyadicGrid_d pairs w K W) (book : TraceDecodeBook_d pairs w K J)
    (small : DyadicSmall_d pairs w K W X) (hk : M.mem k w) :
    ∃ a, M.mem a w ∧ ∃ U,
      (∀ x, M.mem x U ↔ M.mem x P ∧ TraceLateHit_d M w J X a x) ∧
      CantorMass.Open_d M w P U ∧ CantorMass.Light_d pairs w P k U := by
  obtain_dep ⟨j,succ,hj⟩ := hw.1.2 k hk
  obtain_dep ⟨a,aw,X',clip,receipt⟩ := trace_small_tail_tokens Z hw grid small hj
  obtain_dep ⟨U,law,op⟩ := trace_tail_open Z w P J X a
  refine ⟨a,aw,U,law,op,?_⟩
  intro C cl sub
  obtain_dep ⟨m₀,hm₀,bound⟩ := trace_tail_compact Z hw power cl
    (fun x hx => ((law x).mp (sub x hx)).2)
  obtain_dep ⟨n,hn,dec⟩ := cl.2
  obtain_dep ⟨b,hb,ab,mb⟩ := CantorMass.join_nat Z hw aw hm₀
  obtain_dep ⟨m,hm,bm,nm⟩ := CantorMass.join_nat Z hw hb hn
  have am : M.MemberSubset a m := fun x hx => bm x (ab x hx)
  have m₀m : M.MemberSubset m₀ m := fun x hx => bm x (mb x hx)
  obtain_dep ⟨A,word⟩ := CantorMass.words Z m C
  have clipped x (xA : M.mem x A) : ∃ i, M.mem i m ∧ TraceHit_d M J X' i x := by
    obtain_dep ⟨i,im,late,t,g,r,p,ti,tx,ig,tr,ip,px⟩ := bound x ((word x).mp xA).1
    exact ⟨i,m₀m i im,t,g,r,p,ti,tx,ig,tr,ip,(trace_clip_pair clip ip).mpr ⟨px,late⟩⟩
  obtain_dep ⟨T,Pm,Pj,H,code,pm,pj,prod,estimate⟩ := receipt m hm am
  obtain_dep ⟨D,pD⟩ := ZF.exists_powerSet zf k
  obtain_dep ⟨I,G,o,s,oi,si,ne,dI,capDI⟩ := CantorMass.two_slots Z hw hj succ.predecessor_mem pD pj
  obtain_dep ⟨V,pV⟩ := ZF.exists_cartesianProduct zf pairs I T
  have inj := trace_words_token_injection Z hw hm book code
    (fun x hx => ((word x).mp hx).2) clipped pV oi si ne
  obtain_dep ⟨Q,pQ⟩ := ZF.exists_cartesianProduct zf pairs D A
  obtain_dep ⟨L,pL⟩ := ZF.exists_cartesianProduct zf pairs D V
  obtain_dep ⟨N,pN⟩ := ZF.exists_cartesianProduct zf pairs G T
  have cost : CantorMass.Upper_d pairs D A Pm :=
    ⟨Q,pQ,CantorMass.trans Z (CantorMass.product Z pQ pL (CantorMass.refl Z D) inj)
      (CantorMass.trans Z (CantorMass.unassoc Z dI pN pV pL)
        (CantorMass.trans Z (CantorMass.product Z pN prod capDI (CantorMass.refl Z T)) estimate))⟩
  exact ⟨D,pD,CantorMass.start Z hw power hm (CantorMass.later dec nm) pm word cost⟩

/-- Exact first Borel--Cantelli inclusion for the literal fixed dyadic
grid, using the actual fair-coin null predicate of the native library. -/
theoremₛ dyadic_small_trace_null {w K W P J X : M.Domain}
    (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (grid : DyadicGrid_d pairs w K W) (book : TraceDecodeBook_d pairs w K J)
    (small : DyadicSmall_d pairs w K W X) :
    DyadicTraceNull_d pairs w P J X := by
  obtainₛ B,law := ⟪x ∈ P | traceInfHit_sat_l(w,J,X,x)⟫
  refine ⟨B,law,fun x hx => ((law x).mp hx).1,?_⟩
  intro k hk
  obtain_dep ⟨a,aw,U,tail,op,light⟩ := trace_small_open_tail Z hw power grid book small hk
  exact ⟨U,op,light,fun x hx => (tail x).mpr ⟨((law x).mp hx).1,((law x).mp hx).2 a aw⟩⟩

#print axioms trace_small_open_tail
#print axioms dyadic_small_trace_null
end Formalizations.MeetingMADNegativeInner