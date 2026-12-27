import Formalizations.MeetingMADNegativeGlobal.NativeMADReflection
import Formalizations.MeetingMADNegativeInner.SimpleDecoded
import Formalizations.MeetingMADNegativeGlobal.NativeGroundClub

namespace InfinitaryCombinatorics.CountableSupport
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open YesMetaZFC.SetTheory.Ideal YesMetaZFC.SetTheory.InnerModel
open InfinitaryCombinatorics.Jensen
open Formalizations.MeetingMADNegativeInner
open Formalizations.MeetingMADNegativeGlobal
universe u

namespace IndexedFactor
open MADReflection

variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => pairing Z
local_alias "kp" => ZF.modelsKP zf
variable {n : Nat} {ψ : BinarySchema (n+7)} {ρ : Env M n}
variable {ω κ γ P δ F K b D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

/-- Reflection with the fixed diamond book and actual history selection.
The true κ-bound chain condition supplies the ground subclub. -/
theorem diamond_reflection
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (vl : M.SatisfiesSentence Axioms.vl_axiom)
    (hw : M.IsOmega ω) (one : M.IsHartogsNumber pairs κ ω)
    (two : M.IsHartogsNumber pairs γ κ)
    (power : M.IsPowerSetOf P ω) (ch : M.IsCardinalOf pairs κ P)
    {S Pbook book Ppair g : M.Domain}
    (seq : Diamond.Sequence_d γ S Pbook book)
    (cofs : ∀ a, M.mem a S → M.IsCofinality pairs κ a)
    (pairprod : M.IsCartesianProduct pairs Ppair γ γ)
    (pairfn : M.IsSetInjectionFromTo pairs g Ppair γ)
    (factor : Proper Z ψ ρ) (small : LocallyRealSized Z ψ ρ)
    (sep : LocallySeparative Z ψ ρ)
    (it : Row_iteration_d pairs true ω b (successor ψ) ρ δ F K)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    {A : (later).Domain} (mad : ∀ (ez : (later).Models ZFC)
      (e : M.Domain → (later).Domain),
      (∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) →
      MadFamily_d (pairing ez) (e ω) A) :
    ∃ α β B R D' V' F' K' rA an tn un,
      M.mem α γ ∧ M.mem β γ ∧ M.SuccessorOf β α ∧
      Entry_d M α B F ∧ Entry_d M α R K ∧ Entry_d M β D' F ∧ Entry_d M β V' K ∧
      M.IsRestrictionOf pairs F' F β ∧ M.IsRestrictionOf pairs K' K β ∧
      StageInput_d pairs g κ ω γ S book α F' K' b B rA ∧
      names ψ ρ β F' K' B R b an tn un ∧
      Row_next_d M α B R b an tn un D' V' ∧
      let E := extension_l M zf B R B (fun p => M.mem p B ∧ U p)
      ∃ j, ∃ h : PrefixMap Z B R D V U j,
        ∃ (f₀ : M.Domain → E.Domain),
          (∀ a s, Check_d M b a s → Qval_d M B R B (fun p => M.mem p B ∧ U p) s (f₀ a)) ∧
          E.IsOmega (f₀ ω) ∧
        ∃ X' A', Qval_d M B R B (fun p => M.mem p B ∧ U p) rA X' ∧
          SectionRange_d E (f₀ ω) (f₀ α) X' A' ∧
          MadFamily_d (pairing h.zfc) (f₀ ω) A' ∧
          (later).MemberSubset (j A') A := by
  obtain ⟨rule,pr⟩ := rules Z hw factor
  have proper := row_iteration_proper_l Z hw rule pr it
  obtain ⟨wk,kg,inf,regκ,regγ⟩ := successor_facts Z hw one two
  have cc := prefix_chain Z it.1 it.2.1 hw wk regγ regκ kg
    (countable_density Z enum onto hw one two power ch factor small sep it) hd hv
  obtain_dep ⟨density,ez,e,chk,full,inj,nat,one',two',regγ',Q,py,capQ⟩ :=
    two_model_with_density Z enum onto hw one two power ch factor small sep it hd hv gen
  obtain ⟨wk',kg',inf',regκ',_⟩ := successor_facts ez nat one' two'
  have madA := mad ez e chk
  let ze := ZFC.models_zf_l ez
  let kz := ZF.modelsKP ze
  have capA : (later).CardinalLessOrEqual (pairing ez) A (e γ) := by
    obtain_dep ⟨i,ji⟩ := ZF.exists_inclusionInjection ze (pairing ez)
      (show (later).MemberSubset A Q from fun x hx => (py x).mpr (madA.2.1 x hx).1)
    obtain_dep ⟨j,jj⟩ := capQ
    exact ZF.exists_compositionInjection ze (pairing ez) ji jj
  obtain_dep ⟨j,jj⟩ := madA.1
  obtain_dep ⟨n₀,_,hn₀⟩ := nat.1.1
  obtain_dep ⟨Y,hY,_⟩ := jj.1.2.2 n₀ hn₀
  obtain_dep ⟨H,f⟩ := enumerate_family ez capA ⟨Y,hY⟩
  obtain_dep ⟨W,prod⟩ := ZF.exists_cartesianProduct zf pairs γ ω
  have prod' := image_product_l (hEN := ez.1) (hPN := KP.exists_pair kz) e inj full prod
  obtain_dep ⟨X,sub,graph⟩ := graph_exists ez prod' f (fun Y hy => (madA.2.1 Y hy).1)
  have refl : (later).CardinalLessOrEqual (pairing ez) (e κ) (e κ) :=
    ZF.exists_inclusionInjection ze (pairing ez) (fun _ h => h)
  have pb := prefix_bound_of_density Z hw rule pr it power ch inf density ez e chk refl
  obtain_dep ⟨C,G,table⟩ := stage_formula Z it.1 regγ.isLimitOrdinal.1 hd hv gen e chk full inj ω
  have layers := small_layers Z it.1 regγ.isLimitOrdinal.1 hd hv gen ez e full nat py table pb
  obtain_dep ⟨Cw,cw,closed⟩ := witness_club ez nat inf' regγ' wk' kg' py layers madA f
  obtain_dep ⟨d',hd',seed⟩ := seed_bound ez nat regγ' (regγ'.1.1.transitive _ kg' _ wk') madA f
  obtain ⟨d,hd₀,rfl⟩ := (full γ d').mp hd'
  let last := it.1.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp last.base (last.top p (gen.proper p hp).1)
  obtain_dep ⟨CW,cW,memCW⟩ := cc_club_ground Z hw wk kg regγ last.order cc gen gb
    ez e chk full inj regγ' cw
  have og := regγ.1.1.transitive κ kg ω wk
  obtain_dep ⟨CT,cT,tail⟩ := oc_tail_club_l kp regγ.isLimitOrdinal hd₀
  obtain_dep ⟨extra,cextra,extraLaw⟩ := oc_inter_club_l pairs zf hw og regγ cW cT
  obtain_dep ⟨Cpair,cpair,cutPair⟩ := pairCode_club Z hw og regγ pairprod pairfn
  obtain_dep ⟨E,dense,_,cover⟩ := occurrencePool_dense Z vl it.1 it.2.1 regγ og density hd hv
  have infγ : M.IsInfiniteCardinal pairs ω γ :=
    ⟨regγ.1,ZF.exists_inclusionInjection zf pairs (regγ.1.1.transitive.memberSubset og)⟩
  have little : M.CardinalLessOrEqual pairs ω κ :=
    ZF.exists_inclusionInjection zf pairs (regκ.1.1.transitive.memberSubset wk)
  have sizeW := ZF.infinite_product_l pairs zf hw infγ
    (ZF.exists_inclusionInjection zf pairs (fun p (h : M.mem p γ) => h))
    infγ.2 prod
  obtain_dep ⟨r,Cr,simple,val,cr,closure⟩ :=
    CoefficientBook.normalize_with_book Z occurrenceSchema (occurrenceEnv κ F K)
      hw regγ wk kg little infγ sizeW prod last.order last.base dense cc gen e chk full cover sub
  obtain_dep ⟨T,code⟩ := codePoint_set Z g κ ω γ F K b r
  obtain_dep ⟨α,guess,hpair,hcr,hextra,kα,wα,hα,hS,hguess,trace⟩ :=
    diamond_hit_three_clubs Z hw wk kg regγ seq (fun t ht => ((code t).mp ht).1) cpair cr cextra
  obtain ⟨hCW,hCT⟩ := (extraLaw α).mp hextra
  have ecw := memCW _ ((image_member_l e inj full).mpr hCW)
  have dα := ((tail α).mp hCT).2
  obtain_dep ⟨β,succ⟩ := KP.exists_successor kp α
  have βγ : M.mem β γ := by
    obtain_dep ⟨v,hv,av⟩ := regγ.isLimitOrdinal.2.2 α hα
    have subβ : M.MemberSubset β v := by
      intro x hx
      rcases (succ x).mp hx with l | eq
      · exact (regγ.1.1.mem hv).transitive α av x l
      · exact (Z.1.eq_of_same_members x α eq).symm ▸ av
    rcases (KP.successor_isOrdinal kp (regγ.1.1.mem hα) succ).trichotomy Z.1
      (regγ.1.1.mem hv) (KP.difference_exists_d kp) (KP.intersection_exists_d kp β v) with eq | l | gt
    · exact (Z.1.eq_of_same_members β v eq).symm ▸ hv
    · exact regγ.1.1.transitive v hv β l
    · exact (KP.mem_irrefl_d kp v (subβ _ gt)).elim
  obtain_dep ⟨B,R,hb,hr⟩ := prefix_rows Z it.1 hd hα
  obtain_dep ⟨D',V',hd',hv'⟩ := prefix_rows Z it.1 hd βγ
  obtain_dep ⟨F',K',hf,hk,part,action⟩ := row_iteration_step_l zf hw rule it hd' hv'
  have ao := part.1.conditions.1.mem succ.predecessor_mem
  rcases action with ⟨_,next⟩ | lim
  · rw [row_rule_env_cons_l ρ β F' K' b] at next
    obtain_dep ⟨a,B',R',an,tn,un,hs,hb',hr',raw,step⟩ :=
      (successor_denote Z ψ ρ β F' K' b D' V').mp next
    have eq := Structure.SuccessorOf.predecessor_eq Z.1 ao succ hs
    subst a
    have eqB := it.1.conditions.2.1.2 α B' B ((hf.2 α B').mp hb').2 hb
    have eqR := it.1.relations.2.1.2 α R' R ((hk.2 α R').mp hr').2 hr
    subst B' R'
    have cutF i (hi : M.mem i α) C : Entry_d M i C F' ↔ Entry_d M i C F :=
      (hf.2 i C).trans ⟨And.right,fun x => ⟨(succ i).mpr (.inl hi),x⟩⟩
    have cutK i (hi : M.mem i α) C : Entry_d M i C K' ↔ Entry_d M i C K :=
      (hk.2 i C).trans ⟨And.right,fun x => ⟨(succ i).mpr (.inl hi),x⟩⟩
    obtain_dep ⟨W',rA,_,nr,entries,support,agree⟩ :=
      diamond_prefix_name_exact Z regγ hα kα wα it.1 hb hr pairprod pairfn (cutPair α hpair).2
        cutF cutK code trace (closure α hcr)
    have stageInput : StageInput_d pairs g κ ω γ S book α F' K' b B rA :=
      Or.inl ⟨hα,hS,guess,hguess,nr,entries⟩
    have tall := tall_image Z ez e inj full nat wk' regκ' (cofs α hS)
    have seed' : ∃ g, (later).IsSetInjectionFromTo (pairing ez) g (e ω) A ∧
        ∀ n Y, Entry_d (later) n Y g → ∃ i, i ∈ e α ∧ Entry_d (later) i Y H := by
      obtain_dep ⟨g,gi,grows⟩ := seed
      refine ⟨g,gi,?_⟩
      intro n Y ny
      obtain_dep ⟨i,hi,iy⟩ := grows n Y ny
      exact ⟨i,(regγ'.1.1.mem ((image_member_l e inj full).mpr hα)).transitive (e d)
        ((image_member_l e inj full).mpr dα) i hi,iy⟩
    have simpleD : Submatrix.Simple_d M b D W r := by
      intro x hx
      obtain_dep ⟨s,p,hp,tag,i,hi,cs⟩ := simple x hx
      exact ⟨s,p,(dense.1 p hp).1,tag,i,hi,cs⟩
    obtain_dep ⟨j,h,f₀,checks,comm,nat₀,X',A',val',range,mad',sub'⟩ :=
      reflected_candidate Z hw it.1 it.2.1 proper regγ.isLimitOrdinal.1 hα hb hr hd hv
        gen ez e chk full inj nat tall table madA f graph
        (simple_of_checked_entries nr support) simpleD val agree (closed _ ecw) seed'
    exact ⟨α,β,B,R,D',V',F',K',rA,an,tn,un,hα,βγ,succ,hb,hr,hd',hv',hf,hk,
        stageInput,raw,step,j,h,f₀,checks,nat₀,X',A',val',range,mad',sub'⟩
  · exact (successor_not_union_l ao succ lim.sup).elim

#print axioms diamond_reflection
end IndexedFactor
end InfinitaryCombinatorics.CountableSupport
