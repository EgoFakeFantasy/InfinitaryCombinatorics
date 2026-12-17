import PromiseED
import PromiseAnti

/-! Turning limit promises into actual conditions of both forcing notions. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Stem.Limit
open FilterZF
variable {w X N b B A T s t m p q f g i j a k n y v u r Y F G H J L U E P S : M.Domain}
variable {C R : BinarySchema 1}

/-- The conclusion uses an actual condition of the forcing. -/
def Guarded (M : Structure.{u}) (R : BinarySchema 1) (w A m s L U : M.Domain) : Prop :=
  ∃ q, M.mem q A ∧ ∃ G, KPair_d M q s G ∧
    ∀ a, M.mem a m → ∃ g, M.mem g G ∧ Guards_d M R w L U a g

/-- Uniformize the limit promises on the finite rank set. Repeated
promises cause no trouble when taking the range. -/
theoremₛ assemble (hw : M.IsOmega w) (pos : Order_d C R pairs w A T b)
    (hm : M.mem m w) (seq : Sequence pairs w s)
    (valid : ∀ G, Finite_d pairs w G → M.MemberSubset G N → Admits (M := M) C w s G)
    (graphs : ∀ f, M.mem f N → ∀ Y, M.IsPowerSetOf Y w → M.IsSetFunctionFromTo pairs f w Y)
    (each : ∀ a, M.mem a m → ∃ g, M.mem g N ∧ Guards_d M R w L U a g) :
    Guarded M R w A m s L U := by
  let ρ := (((Definable.nilEnv w).push w).push L).push U
  let φ : BinarySchema 3 := {
    code := closedₛ guards_m R (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel a g : φ.denote ρ a g ↔ Guards_d M R w L U a g :=
    readₛ guards_sat_l M R Z.1 ((ρ.push a).push g)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨J,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := m) (Y := N) (by
    intro a ha
    obtain_dep ⟨g,hg,guard⟩ := each a ha
    exact ⟨g,hg,(rel a g).mpr guard⟩)
  obtainₛ G,ran := ⟪ranₛ(J)⟫
  have sub : M.MemberSubset G N := fun g hg =>
    ((ran g).mp hg).elim fun _ e => fn.output_mem_of_pairMember e
  have ord := hw.isOrdinal kp
  have fin : Finite_d pairs w G :=
    ⟨m,hm,small_range Z (ord.mem hm) (ZF.exists_inclusionInjection zf pairs (fun _ h => h))
      fn.1 fn.2.1 ran⟩
  obtain_dep ⟨q,qs⟩ := (pairs).total s G
  refine ⟨q,?_,G,qs,fun a ha => ?_⟩
  · obtain_dep ⟨_,⟨Y,W,P,Q,py,prod,pp,pq,sp⟩,mem,_⟩ := pos
    refine (mem q).mpr ⟨(sp q).mpr ⟨s,(pp s).mpr ?_,G,(pq G).mpr ?_,qs⟩,
      s,G,qs,valid G fin sub⟩
    · intro v hv
      obtain_dep ⟨n,hn,fs⟩ := seq
      obtain_dep ⟨i,a,ia⟩ := fs.1.1 v hv
      have e : Entry_d M i a s := ⟨v,ia,hv⟩
      exact (prod v).mpr ⟨i,ord.transitive n hn i (fs.input_mem_of_pairMember e),
        a,(py a).mpr (ord.transitive.memberSubset (fs.output_mem_of_pairMember e)),ia⟩
    intro g hg
    have fg := graphs g (sub g hg) Y py
    apply (pp g).mpr
    intro v hv
    obtain_dep ⟨i,a,ia⟩ := fg.1.1 v hv
    have e : Entry_d M i a g := ⟨v,ia,hv⟩
    exact (prod v).mpr ⟨i,fg.input_mem_of_pairMember e,a,fg.output_mem_of_pairMember e,ia⟩
  obtain_dep ⟨g,_,ag⟩ := fn.2.2 a ha
  exact ⟨g,(ran g).mpr ⟨a,ag⟩,(rel a g).mp (law a g ag)⟩

theoremₛ ed_side (hw : M.IsOmega w) (pos : Order_d natStemTest diffTest pairs w A T b)
    (filter : Free pairs w U) (hm : M.mem m w) (seq : Sequence pairs w s)
    (ranked : Ranked pairs natStemTest w A m s J L) :
    Guarded M diffTest w A m s L U := by
  obtain_dep ⟨N,space⟩ := ZF.exists_functionSpace zf pairs w w
  apply assemble Z hw pos hm seq (N := N)
  · exact fun G fin sub => (nat_read Z w s G).mpr
      ⟨seq,fin,fun g hg => (space g).mp (sub g hg)⟩
  · exact fun f hf Y py => ((space f).mp hf).mono_target_l pairs
      (fun x hx => (py x).mpr ((hw.isOrdinal kp).transitive.memberSubset hx))
  intro a _
  obtain_dep ⟨g,fg,guard⟩ := ed_promise Z hw filter ranked a
  exact ⟨g,(space g).mpr fg,guard⟩

theoremₛ anti_side (hw : M.IsOmega w) (pos : Order_d antiStemTest avoidTest pairs w A T b)
    (filter : Free pairs w U) (hm : M.mem m w) (seq : Sequence pairs w s)
    (ranked : Ranked pairs antiStemTest w A m s J L) :
    Guarded M avoidTest w A m s L U := by
  obtainₛ Y,py := ⟪𝒫(w)⟫
  obtain_dep ⟨P,space⟩ := ZF.exists_functionSpace zf pairs w Y
  obtainₛ N,law := ⟪f ∈ P | slalom_sat_l(w,f,w)⟫ using pairs
  apply assemble Z hw pos hm seq (N := N)
  · exact fun G fin sub => (anti_read Z w s G).mpr
      ⟨seq,fin,fun g hg => ((law g).mp (sub g hg)).2⟩
  · exact fun f hf _ pow => slalom_fn Z pow ((law f).mp hf).2
  intro a _
  obtain_dep ⟨g,fg,guard⟩ := anti_promise Z hw filter ranked a
  exact ⟨g,(law g).mpr ⟨(space g).mpr (slalom_fn Z py fg),fg⟩,guard⟩

end Stem.Limit


end InfinitaryCombinatorics.CountableSupport
