import MadBlockHistory
import MadBlockRows

/-! An uncountable family with countably many exceptions to each live block test. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mad.Blocks
variable {w κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r f e t P W γ δ α : M.Domain}

/-- The initial segment ending at the rank of T captures all the
members that omit every block of T. -/
theoremₛ protected_of_history (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (lim : M.IsLimitOrdinal κ) (base : Seed pairs w S)
    (blocks : Space pairs w D) (py : M.IsPowerSetOf W D) (rank : M.IsSetInjectionFromTo pairs E W κ)
    (seq : M.IsSequenceOfLength pairs F κ) (past : Past_d M S F A)
    (hit : ∀ i X, Entry_d M i X F → ∀ T, Early_d M E i T → Live_d pairs w A T →
      ∃ s, M.mem s T ∧ M.MemberSubset s X) : Protected_d pairs w A := by
  intro Y sub bad
  by_cases some : ∃ a, M.mem a Y
  · obtain_dep ⟨T,td,live,no⟩ := omitted Z hw blocks some bad
    obtain_dep ⟨i,hi,ti⟩ := rank.1.2.2 T ((py T).mpr td)
    obtain_dep ⟨j,hj,ij⟩ := lim.2.2 i hi
    obtainₛ H,cut := ⟪F ↾ j⟫ using pairs
    have fn := cut.isSetFunction seq.2.1
    have dom := cut.isDomainOf seq.2.2 (one.1.transitive.memberSubset hj)
    obtainₛ R,ran := ⟪ranₛ(H)⟫
    obtain_dep ⟨B,join⟩ := KP.exists_unionOfTwo kp S R
    have count := small_range Z (hw.isOrdinal kp) ((one.2 j (one.1.mem hj)).mp hj) fn dom ran
    apply BlockSplitting.small_subset Z _ (ZF.countable_union_two_l pairs zf hw base.small count join)
    intro a ha
    apply (join a).mpr
    rcases (past a).mp (sub a ha) with h | ⟨k,ka⟩
    · exact Or.inl h
    refine Or.inr ((ran a).mpr ⟨k,(cut.2 k a).mpr ⟨?_,ka⟩⟩)
    have hk := (seq.2.2 k).mpr ⟨a,ka⟩
    rcases one.1.wellOrder.linear.compare k hk i hi with eq | ki | ik
    · exact (Z.1.eq_of_same_members k i eq).symm ▸ ij
    · exact (one.1.mem hj).transitive i ij k ki
    obtain_dep ⟨s,hs,sa⟩ := hit k a ka T ⟨i,ik,ti⟩ live
    exact (no a ha s hs sa).elim
  exact ZF.exists_inclusionInjection zf pairs (fun a ha => (some ⟨a,ha⟩).elim)

private theoremₛ self_meet (big : InfiniteReal_d M w X) : MeetsInf_d M w X X := by
  intro n hn
  obtain_dep ⟨m,mx,nm⟩ := big.2 n hn
  exact ⟨m,mx,mx,nm⟩

/-- Under CH there is an uncountable MAD family of size ℵ₁ with the
uniform gap property. In particular it is tight. -/
theoremₛ ground (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (power : M.IsPowerSetOf P w) (ch : M.IsCardinalOf pairs κ P) :
    ∃ A, M.CardinalLessOrEqual pairs A κ ∧ ¬ M.CardinalLessOrEqual pairs A w ∧
      Protected_d pairs w A ∧ MadFamily_d pairs w A ∧ Tight_d pairs w A := by
  obtain_dep ⟨S,base⟩ := seed Z hw power
  obtain_dep ⟨D,blocks,p,hp⟩ := space Z hw
  obtainₛ W,py := ⟪𝒫(D)⟫
  obtain_dep ⟨q,hq⟩ := ZF.power_injection_l pairs zf py power hp
  obtain_dep ⟨g,hg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨E,rank⟩ := ZF.exists_compositionInjection zf pairs hq hg.1
  obtain_dep ⟨F,seq,step⟩ := history Z hw one base blocks py rank
  obtain_dep ⟨R,ran⟩ := ZF.exists_range_of_setFunction zf pairs seq.2.1 seq.2.2
  obtain_dep ⟨A,join⟩ := KP.exists_unionOfTwo kp S R
  have past : Past_d M S F A := fun x => (join x).trans (or_congr Iff.rfl (ran x))
  have sub : M.MemberSubset S A := fun x hx => (past x).mpr (.inl hx)
  have inf a (ha : M.mem a A) : InfiniteReal_d M w a := by
    rcases (past a).mp ha with h | ⟨i,ia⟩
    · exact base.inf a h
    exact (step i a ia).1
  have ad a (ha : M.mem a A) x (hx : M.mem x A) (meet : MeetsInf_d M w a x) : a = x := by
    rcases (past a).mp ha with h | ⟨i,ia⟩
    · rcases (past x).mp hx with u | ⟨j,jx⟩
      · exact base.ad a h x u meet
      exact ((step j x jx).2.1 a h (meets_swap meet)).elim
    rcases (past x).mp hx with u | ⟨j,jx⟩
    · exact ((step i a ia).2.1 x u meet).elim
    rcases one.1.wellOrder.linear.compare i ((seq.2.2 i).mpr ⟨a,ia⟩)
        j ((seq.2.2 j).mpr ⟨x,jx⟩) with eq | ij | ji
    · exact seq.2.1.2 j a x (Z.1.eq_of_same_members i j eq ▸ ia) jx
    · exact ((step j x jx).2.2.1 i ij a ia (meets_swap meet)).elim
    exact ((step i a ia).2.2.1 j ji x jx meet).elim
  have inj : M.IsSetInjectionFromTo pairs F κ A := by
    refine ⟨⟨seq.2.1,seq.2.2,?_⟩,?_⟩
    · intro i hi
      obtain_dep ⟨a,ia⟩ := (seq.2.2 i).mp hi
      exact ⟨a,(past a).mpr (.inr ⟨i,ia⟩),ia⟩
    intro i j a ia ja
    have meet := self_meet (step i a ia).1
    rcases one.1.wellOrder.linear.compare i ((seq.2.2 i).mpr ⟨a,ia⟩)
        j ((seq.2.2 j).mpr ⟨a,ja⟩) with eq | ij | ji
    · exact Z.1.eq_of_same_members i j eq
    · exact ((step j a ja).2.2.1 i ij a ia meet).elim
    exact ((step i a ia).2.2.1 j ji a ja meet).elim
  have large : ¬ M.CardinalLessOrEqual pairs A w := by
    rintro ⟨h,hh⟩
    exact KP.mem_irrefl_d kp κ ((one.2 κ one.1).mpr (ZF.exists_compositionInjection zf pairs inj hh))
  obtain_dep ⟨γ,two⟩ := ZF.exists_hartogsNumber zf pairs κ
  obtain_dep ⟨_,cof⟩ := (successor_facts Z hw one two).2.2.2.1.hasCofinalSequence
  have keep := protected_of_history Z hw one cof.isLimitOrdinal base blocks py rank seq past
    (fun i X ix => (step i X ix).2.2.2 A past)
  obtain_dep ⟨u,hu⟩ := ZF.exists_inclusionInjection zf pairs
    (show M.MemberSubset A P from fun x hx => (power x).mpr (inf x hx).1)
  obtain_dep ⟨v,hv⟩ := ZF.exists_inclusionInjection zf pairs sub
  obtain_dep ⟨f,hf⟩ := base.large
  exact ⟨A,ZF.exists_compositionInjection zf pairs hu hg.1,large,keep,
    maximal Z hw large keep (ZF.exists_compositionInjection zf pairs hf hv) inf ad⟩

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
