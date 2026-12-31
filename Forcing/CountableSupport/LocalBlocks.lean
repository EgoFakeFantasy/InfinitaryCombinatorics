import YesMetaZFC.SetTheory.Combinatorics.IntervalWindow
import CanonicalNames

/-! Regroup coordinates to compare localization systems of different widths. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace WidthCoding
open YesMetaZFC.SetTheory.Combinatorics
variable {w h k A J E L i j f g s B X v R : M.Domain}

/-- Divergence along the whole tail. No monotonicity is imposed. -/
def Diverges (M : Structure.{u}) (w h : M.Domain) : Prop :=
  ∀ m, M.mem m w → ∃ t, M.mem t w ∧ ∀ i, M.mem i w → ¬ M.mem i t →
    ∃ b, M.mem b w ∧ Entry_d M i b h ∧ M.mem m b

/-- Each i in block j lies below the length L(j) of the prefix
encoded there. The initial block can be ignored in the eventual
relation. Noninitial blocks have enough space to decode k(j) values. -/
structure Blocks (I : kpair_convention_l.Interpretation M) (w h k L J : M.Domain) : Prop where
  lengths : M.IsSetFunctionFromTo I L w w
  index : M.IsSetFunctionFromTo I J w w
  covered : ∀ i j v, Entry_d M i j J → Entry_d M j v L → M.mem i v
  room : ∀ i j b d, Entry_d M i j J → (∃ r, M.mem r j) →
    Entry_d M i b h → Entry_d M j d k → M.mem d b
  later : ∀ t, M.mem t w → ∃ n, M.mem n w ∧ ∀ i j, Entry_d M i j J → ¬ M.mem i n → M.mem t j

variable (M : Structure.{u}) in
private set_predicate Threshold_d / threshold_m (w h k r t) in M :=
  ⟪∀ j d, Formula.satisfies_isSuccessor_iff(j,r) → entry_sat_l(j,d,k) →
    ∀ i ∈ w, i ∉ t → ∀ b, entry_sat_l(i,b,h) → d ∈ b⟫

private theoremₛ thresholds (hw : M.IsOmega w) (fh : M.IsSetFunctionFromTo pairs h w w)
    (fk : M.IsSetFunctionFromTo pairs k w w) (grow : Diverges M w h) :
    ∃ R, M.IsSetFunctionFromTo pairs R w w ∧
      ∀ r t, Entry_d M r t R → Threshold_d M w h k r t := by
  let ρ := (((Definable.nilEnv w).push w).push h).push k
  let φ : BinarySchema 3 := {
    code := closedₛ threshold_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel r t : φ.denote ρ r t ↔ Threshold_d M w h k r t :=
    readₛ threshold_sat_l M Z.1 ((ρ.push r).push t)
      (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨R,fn,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro r hr
    obtain_dep ⟨j,sj,hj⟩ := hw.1.2 r hr
    obtain_dep ⟨d,hd,jd⟩ := fk.2.2 j hj
    obtain_dep ⟨t,ht,after⟩ := grow d hd
    refine ⟨t,ht,(rel r t).mpr ?_⟩
    intro l a sl la i hi late b ib
    have e := sl.eq Z.1 sj
    subst l
    obtain_dep ⟨c,_,ic,dc⟩ := after i hi late
    exact fk.1.2 j d a jd la ▸ fh.1.2 i c b ic ib ▸ dc)
  exact ⟨R,fn,fun r t rt => (rel r t).mp (law r t rt)⟩

private theoremₛ ends (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo pairs A w w) :
    ∃ L, M.IsSetFunctionFromTo pairs L w w ∧
      ∀ j v m, Entry_d M j v L → M.SuccessorOf m j → Entry_d M m v A := by
  obtainₛ S, fs, law := ⟪j ∈ w ↦ m ∈ w | Formula.satisfies_isSuccessor_iff(m,j)⟫ using pairs
  case total =>
    intro j hj
    obtain_dep ⟨m,sm,_⟩ := hw.1.2 j hj
    exact ⟨m,sm⟩
  case unique => exact fun _ _ _ _ a b => a.eq Z.1 b
  case bound =>
    intro j m hj sm
    obtain_dep ⟨u,su,hu⟩ := hw.1.2 j hj
    exact (su.eq Z.1 sm) ▸ hu
  obtain_dep ⟨L,fl,comp⟩ := ZF.exists_compositionFunction zf pairs fs fn
  refine ⟨L,fl,?_⟩
  intro j v m jv sm
  obtain_dep ⟨_,n,jn,nv⟩ := (comp j v).mp jv
  exact (((law j n).mp jn).2.eq Z.1 sm) ▸ nv

/-- Apply the internal interval partition lemma to the thresholds
for the *next* width, so k(j) is already available when block j starts. -/
theoremₛ blocks (hw : M.IsOmega w) (fh : M.IsSetFunctionFromTo pairs h w w)
    (fk : M.IsSetFunctionFromTo pairs k w w) (grow : Diverges M w h) :
    ∃ L J, Blocks pairs w h k L J := by
  obtain_dep ⟨R,fr,large⟩ := thresholds Z hw fh fk grow
  obtain_dep ⟨A,ha⟩ := ev_boundaries_l pairs Z hw fr
  obtain_dep ⟨J,fj,_,block⟩ := ev_block_index_l pairs zf hw ha
  obtain_dep ⟨L,fl,last⟩ := ends Z hw ha.1
  have ord := hw.isOrdinal kp
  refine ⟨L,J,fl,fj,?_,?_,?_⟩
  · intro i j v ij jv
    obtain_dep ⟨_,m,u,t,sm,_,mt,_,it⟩ := (block i j).mp ij
    exact (ha.1.1.2 m t v mt (last j v m jv sm)) ▸ it
  · intro i j b d ij nonempty ib jd
    obtain_dep ⟨hi,_,x,_,_,jx,_,xi,_⟩ := (block i j).mp ij
    obtain_dep ⟨r,hr,sj⟩ := hw.exists_predecessor_of_mem_of_nonempty zf
      (fj.output_mem_of_pairMember ij) nonempty
    obtain_dep ⟨u,_,ru⟩ := ha.1.2.2 r hr
    obtain_dep ⟨t,_,rt⟩ := fr.2.2 r hr
    have tx := ha.2.2.2 r j u x sj ru jx r t (ev_boundaries_cofinal_l pairs zf hw ha r u ru) rt
    have ti := ev_lt_ord_le_l (ord.mem hi) tx xi
    exact large r t rt j d sj jd i hi
      (fun it => KP.mem_irrefl_d kp i ((ord.mem hi).transitive t ti i it)) b ib
  intro t ht
  obtain_dep ⟨r,sr,hr⟩ := hw.1.2 t ht
  obtain_dep ⟨n,hn,rn⟩ := ha.1.2.2 r hr
  refine ⟨n,hn,?_⟩
  intro i j ij late
  obtain_dep ⟨hi,bi⟩ := (block i j).mp ij
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 r hr
  obtain_dep ⟨v,_,mv⟩ := ha.1.2.2 m hm
  have ni : Ev_ord_le_d n i := by
    rcases ord.compare_eq_l Z.1 hn hi with e | lt | gt
    · exact .inr e
    · exact .inl lt
    exact (late gt).elim
  have rj := ev_blocks_order_l pairs zf hw ha ni
    ⟨m,n,v,sm,rn,mv,.inr rfl,ha.2.1 r m n v sm.predecessor_mem rn mv⟩ bi
  exact ev_lt_ord_le_l (ord.mem (fj.output_mem_of_pairMember ij)) sr.predecessor_mem rj

end WidthCoding

end InfinitaryCombinatorics.CountableSupport
