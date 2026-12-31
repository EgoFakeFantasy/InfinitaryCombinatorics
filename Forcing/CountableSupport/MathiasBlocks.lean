import MathiasDecision
import PureLetters

/-! Mathias pure decisions for bounded name tables. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

theoremₛ pure_choices (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (tab : Bounding.Table M ω A T H) (s : M.Domain) :
    ∃ C, Narrow.PureChoice M A T H C ∧ ∀ p, M.mem p C ↔
      M.mem p A ∧ ∃ b, KPair_d M p s b := by
  obtainₛ C,law := ⟪p ∈ A | ∃ b, kpair_sat_l(p,s,b)⟫
  refine ⟨C,⟨fun p hp => ((law p).mp hp).1,?_⟩,law⟩
  intro p pc i x
  obtain_dep ⟨hp,a,ps⟩ := (law p).mp pc
  obtainₛ D,hit := ⟪r ∈ A | Bounding.mark_sat_l(H,i,x,r)⟫
  obtain_dep ⟨q,c,hq,qs,qp,answer⟩ := pure_decision Z hw pos (D := D) (by
    intro r y rd hy yr
    obtain ⟨hr,marked⟩ := (hit r).mp rd
    exact (hit y).mpr ⟨hy,tab.down r y hr hy yr i x marked⟩) hp ps
  refine ⟨q,(law q).mpr ⟨hq,c,qs⟩,qp,?_⟩
  rcases answer with yes | no
  · left
    intro r hr rq
    obtain_dep ⟨y,hy,yr,yd⟩ := yes r hr rq
    exact ⟨y,hy,yr,((hit y).mp yd).2⟩
  exact .inr (fun r hr rq h => no r hr rq ((hit r).mpr ⟨hr,h⟩))

variable (M : Structure.{u}) in
private set_predicate Block_d / block_m (A T H F i p) in M :=
  ⟪∃ d, entry_sat_l(i,d,F) ∧ Narrow.reads_sat_l(A,T,H,d,p)⟫

/-- Use the same fusion principle as in pure decision, this time
applying it to a prescribed sequence of finite prefixes. -/
theoremₛ block_rule (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (tab : Bounding.Table M ω A T H) (valid : Narrow.Valid M a H)
    (fa : Narrow.Positive_d pairs ω a) (fn : M.IsSetFunctionFromTo pairs F ω ω) :
    ∃ R, Rule pairs ω R (fun _ _ _ => True) ∧ ∀ i p, Entry_d M i p R →
      ∀ d, Entry_d M i d F → Narrow.Reads_d M A T H d p := by
  let ρ := ((((Definable.nilEnv ω).push A).push T).push H).push F
  let φ : BinarySchema 4 := {
    code := closedₛ block_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel i p : φ.denote ρ i p ↔ Block_d M A T H F i p :=
    readₛ block_sat_l M Z.1 ((ρ.push i).push p)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨R,_,graph⟩ := name_rows_l M kp (ZF.separates_l zf) φ ρ A ω
  have read i p : Entry_d M i p R ↔ M.mem i ω ∧ M.mem p A ∧ Block_d M A T H F i p :=
    (graph i p).trans (and_congr Iff.rfl (and_congr Iff.rfl (rel i p)))
  refine ⟨R,⟨?_,?_,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩,?_⟩
  · intro i t b hi pool _
    obtain_dep ⟨C,pure,law⟩ := pure_choices Z hw pos tab t
    obtain_dep ⟨p,pt⟩ := (pairs).total t b
    have hp := (pos.1 p).mpr ⟨t,b,pt,pool⟩
    obtain_dep ⟨d,hd,id'⟩ := fn.2.2 i hi
    obtain_dep ⟨q,qc,qp,dec⟩ := Narrow.pure_block Z hw tab valid fa pure
      ((law p).mpr ⟨hp,b,pt⟩) d hd
    obtain_dep ⟨hq,c,qt⟩ := (law q).mp qc
    exact ⟨c,(below_parts Z pos pt qt qp).2.1,(components Z pos qt hq).2.2.2.1,
      q,qt,(read i q).mpr ⟨hi,hq,d,id',dec⟩⟩
  · rintro i t b c hi _ ⟨p,pt,ip⟩ cb big
    obtain_dep ⟨_,hp,d,id',ok⟩ := (read i p).mp ip
    obtain_dep ⟨q,qt⟩ := (pairs).total t c
    obtain ⟨hq,qp⟩ := tail_le Z pos hp pt qt cb big
    exact ⟨q,qt,(read i q).mpr ⟨hi,hq,d,id',Narrow.reads_down tab hp hq qp ok⟩⟩
  intro i p ip d id'
  obtain_dep ⟨_,_,k,ik,ok⟩ := (read i p).mp ip
  exact fn.1.2 i k d ik id' ▸ ok

end Mathias

end InfinitaryCombinatorics.CountableSupport
