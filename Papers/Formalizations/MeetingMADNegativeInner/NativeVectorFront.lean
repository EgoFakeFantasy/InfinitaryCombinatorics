import Formalizations.MeetingMADNegativeInner.NativeFiniteFront
import Formalizations.MeetingMADNegativeInner.NativeStopSet
import Formalizations.MeetingMADNegativeInner.NativeFrontPredense
import PureLetters
import SlalomCodes

/-! Finite actual name vectors on a minimum-rank weighted front. -/
namespace Formalizations.MeetingMADNegativeInner

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.SetTheory.Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M Z.1 (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP zf

variable {w A U K D S C R top H a d j E B T s : M.Domain}

private theorem all_pure_choices (tab : Bounding.Table M w C R H) :
    Narrow.PureChoice M C R H C := by
  refine ⟨fun _ h => h,?_⟩
  intro p hp i x
  by_cases yes : ∃ q, M.mem q C ∧ Entry_d M q p R ∧ Bounding.Mark_d M H i x q
  · obtain ⟨q,hq,qp,mark⟩ := yes
    refine ⟨q,hq,qp,.inl ?_⟩
    intro r hr rq
    exact ⟨r,hr,tab.refl r hr,tab.down q r hq hr rq i x mark⟩
  exact ⟨p,hp,tab.refl p hp,.inr fun q hq qp h => yes ⟨q,hq,qp,h⟩⟩

private theoremₛ vector_alphabet (hw : M.IsOmega w) (hd : M.mem d w)
    (fa : Narrow.Positive_d pairs w a) :
    ∃ m, M.mem m w ∧ ∀ i, M.mem i d → ∀ z, Entry_d M i z a → M.mem z m := by
  have finite : Finite_d pairs w d := ⟨d,hd,ZF.exists_inclusionInjection zf pairs (fun _ h => h)⟩
  let ρ := (Definable.nilEnv w).push a
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have rel i z : φ.denote ρ i z ↔ Entry_d M i z a :=
    readₛ entry_sat_l M Z.1 ((ρ.push i).push z) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨m,hm,cap⟩ := WidthCoding.finite_threshold Z hw finite φ ρ (by
    intro i hi
    obtain_dep ⟨x,hx,ix⟩ := fa.1.2.2 i ((hw.isOrdinal kp).transitive d hd i hi)
    exact ⟨x,hx,(rel i x).mpr ix⟩)
  refine ⟨m,hm,?_⟩
  intro i hi z iz
  obtain_dep ⟨x,hx,ix⟩ := cap i hi
  exact fa.1.1.2 i x z ((rel i x).mp ix) iz ▸ hx

variable (M : Structure.{u}) in
private set_predicate VectorStop_d / vectorStop_m (C R H B v Zs) in M :=
  ⟪∀ Y, Y ∈ Zs ↔ Y ∈ B ∧ ∀ i x, entry_sat_l(i,x,v) → Narrow.decides_sat_l(C,R,H,i,x,Y)⟫

/-- Every internally finite alphabet gives a finite family of literal stop sets;
the front theorem picks one entire vector, not coordinatewise incompatible
choices. Predensity transfers the selected vector to the whole front. -/
theoremₛ native_vector_front
    (hw : M.IsOmega w) (space : Fseq_space_d pairs w D S)
    (fnK : M.IsSetFunctionFromTo pairs K w w)
    (free : ∀ Y, M.mem Y U → ¬Finite_d pairs w Y)
    (ram : RawHomFinite_d pairs w U)
    (pos : PacketPoset_d pairs w A U K D S C R top)
    (tab : Bounding.Table M w C R H)
    (valid : Narrow.Valid M a H) (fa : Narrow.Positive_d pairs w a)
    (tree : BudgetTree_d pairs w A U K D S T s)
    (hj : M.mem j w) (hd : M.mem d w)
    (stop : PacketStopSet_d pairs w A U K D S C R E j B) :
    ∃ Q, PacketFront_d pairs w A U K D S T B s Q ∧ Narrow.Reads_d M C R H d Q := by
  obtain_dep ⟨m,hm,cap⟩ := vector_alphabet Z hw hd fa
  obtainₛ W,sp := ⟪d ⟶ m⟫ using pairs
  have finite := Narrow.finite_words Z hw hd hm sp
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet zf B
  let ρ := (((((Definable.nilEnv w).push C).push R).push H).push B)
  let φ : BinarySchema 4 := { code := closedₛ vectorStop_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel v Zs : φ.denote ρ v Zs ↔ VectorStop_d M C R H B v Zs :=
    readₛ vectorStop_sat_l M Z.1 ((ρ.push v).push Zs)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨L,fl,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := W) (Y := P) (by
    intro v hv
    obtainₛ Zs,cut := ⟪Y ∈ B | ∀ i x, entry_sat_l(i,x,v) → Narrow.decides_sat_l(C,R,H,i,x,Y)⟫
    exact ⟨Zs,(power Zs).mpr (fun Y h => ((cut Y).mp h).1),(rel v Zs).mpr cut⟩)
  obtain_dep ⟨F,ran⟩ := ZF.exists_range_of_setFunction zf pairs fl.1 fl.2.1
  obtain_dep ⟨n,hn,size⟩ := finite
  have finF : Finite_d pairs w F := ⟨n,hn,small_range Z ((hw.isOrdinal kp).mem hn) size fl.1 fl.2.1 ran⟩
  have dense Q (qt : BudgetTree_d pairs w A U K D S Q s) (_sub : M.MemberSubset Q T) :
      ∃ Y t Zs, M.mem Zs F ∧ M.mem Y Zs ∧ BudgetTree_d pairs w A U K D S Y t ∧
        M.MemberSubset Y Q ∧ M.MemberSubset s t := by
    have qc := (pos.2.1 Q).mpr ⟨qt.1.1,s,qt⟩
    obtain_dep ⟨q,hq,qq,reads⟩ := Narrow.pure_block Z hw tab valid fa (all_pure_choices tab) qc d hd
    have subq := ((pos.2.2.2.1 q Q).mp qq).2.2
    obtain_dep ⟨t,bt⟩ := ((pos.2.1 q).mp hq).2
    obtain_dep ⟨Y,u,yb,by',yq,tu⟩ := native_stop_dense Z hw space free pos hj stop bt
    have yc := (pos.2.1 Y).mpr ⟨by'.1.1,u,by'⟩
    have yQ : M.MemberSubset Y Q := fun x hx => subq x (yq x hx)
    have yR := (pos.2.2.2.1 Y q).mpr ⟨yc,hq,yq⟩
    have rd := Narrow.reads_down tab hq yc yR reads
    let η := ((((Definable.nilEnv w).push C).push R).push H).push Y
    let ψ : BinarySchema 4 := { code := closedₛ Narrow.decides_m (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest (.bound 2) }
    have dec i x : ψ.denote η i x ↔ Narrow.Decides_d M C R H i x Y :=
      readₛ Narrow.decides_sat_l M Z.1 ((η.push i).push x) (.bound 5) (.bound 4) (.bound 3) (.bound 1) .newest (.bound 2)
    obtain_dep ⟨v,fv,vd⟩ := ZFC.uniformize_formula_l pairs Z ψ η (X := d) (Y := m) (by
      intro i hi
      obtain_dep ⟨x,hx⟩ := rd i hi
      obtain_dep ⟨p,hp,_,hit⟩ := hx Y yc (tab.refl Y yc)
      obtain_dep ⟨z,hz,iz⟩ := fa.1.2.2 i ((hw.isOrdinal kp).transitive d hd i hi)
      exact ⟨x,((hw.isOrdinal kp).mem hm).transitive z (cap i hi z iz) x (valid p i x hit z iz),(dec i x).mpr hx⟩)
    have vw := (sp v).mpr fv
    obtain_dep ⟨Zs,_,vl⟩ := fl.2.2 v vw
    refine ⟨Y,u,Zs,(ran Zs).mpr ⟨v,vl⟩,((rel v Zs).mp (law v Zs vl) Y).mpr ⟨yb,fun i x h => (dec i x).mp (vd i x h)⟩,
      by',yQ,packet_trunk_le Z hw free space qt by' yQ⟩
  obtain_dep ⟨Zs,zF,Q,front⟩ := native_finite_front_dense Z hw space tree fnK free ram finF dense
  obtain_dep ⟨v,vl⟩ := (ran Zs).mp zF
  have vz := (rel v Zs).mp (law v Zs vl)
  have fv := (sp v).mp (fl.input_mem_of_pairMember vl)
  have qc := (pos.2.1 Q).mpr ⟨front.1.1.1,s,front.1⟩
  refine ⟨Q,native_front_stop_weaken Z (fun Y hy => ((vz Y).mp hy).1) front,?_⟩
  intro i hi
  obtain_dep ⟨x,_,ix⟩ := fv.2.2 i hi
  refine ⟨x,?_⟩
  intro r hr rq
  obtain_dep ⟨Y,yz,yc,p,hp,pr,py⟩ := native_front_predense Z hw space free pos front hr ((pos.2.2.2.1 r Q).mp rq).2.2
  have hd' := ((vz Y).mp yz).2 i x ix
  obtain_dep ⟨q,hq,qp,hit⟩ := hd' p hp ((pos.2.2.2.1 p Y).mpr ⟨hp,yc,py⟩)
  exact ⟨q,hq,tab.trans q p r hq hp hr qp ((pos.2.2.2.1 p r).mpr ⟨hp,hr,pr⟩),hit⟩

#print axioms native_vector_front
end Formalizations.MeetingMADNegativeInner
