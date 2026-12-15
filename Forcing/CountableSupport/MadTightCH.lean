import MadChoice

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Mad

variable {w κ P A S X Y : M.Domain}

theorem meets_swap (h : MeetsInf_d M w X Y) : MeetsInf_d M w Y X := by
  intro n hn
  obtain_dep ⟨m, mx, my, nm⟩ := h n hn
  exact ⟨m, my, mx, nm⟩

/-- CH in this structure suffices for a single member meeting each
countable list of positive sets. We enumerate relations, not names or
external ω-sequences. Positivity is tested against the final family. -/
theorem one_hit_of_ch (hw : M.IsOmega w) (one : M.IsHartogsNumber pairs κ w)
    (power : M.IsPowerSetOf P w) (ch : M.IsCardinalOf pairs κ P) :
    ∃ A, MadFamily_d pairs w A ∧ OneHit_d pairs w A := by
  obtain_dep ⟨B, bp, fam⟩ := exists_mad Z hw power
  obtain_dep ⟨f, inj⟩ := fam.1
  obtain_dep ⟨S, ran⟩ := ZF.exists_range_of_setFunction zf pairs inj.1.1 inj.1.2.1
  have sb : M.MemberSubset S B := by
    intro a ha
    obtain_dep ⟨j, ja⟩ := (ran a).mp ha
    exact inj.1.output_mem_of_pairMember ja
  have refl : M.CardinalLessOrEqual pairs w w := ZF.exists_inclusionInjection zf pairs (fun _ h => h)
  have count := small_range Z (hw.isOrdinal kp) refl inj.1.1 inj.1.2.1 ran
  obtain_dep ⟨o, _, ho⟩ := hw.1.1
  obtain_dep ⟨s, _, os⟩ := inj.1.2.2 o ho
  obtain_dep ⟨W, prod⟩ := ZF.exists_cartesianProduct zf pairs w w
  obtain_dep ⟨D, all⟩ := ZF.exists_powerSet zf W
  obtain_dep ⟨p, pp⟩ := ZF.countable_product_l pairs zf hw refl refl prod
  obtain_dep ⟨q, pq⟩ := ZF.power_injection_l pairs zf all power pp
  obtain_dep ⟨g, gg⟩ := ch.2.symm zf pairs
  obtain_dep ⟨E, enum⟩ := ZF.exists_compositionInjection zf pairs pq gg.1
  obtain_dep ⟨F, fn, step⟩ := choose_history Z one
    (show M.MemberSubset S P from fun a ha => bp a (sb a ha)) ⟨s, (ran s).mpr ⟨o, os⟩⟩ E
  obtain_dep ⟨U, image⟩ := ZF.exists_range_of_setFunction zf pairs fn.1 fn.2.1
  obtain_dep ⟨A, both⟩ := KP.exists_unionOfTwo kp S U
  have row x (h : M.mem x A) : M.mem x S ∨
      ∃ i, M.mem i κ ∧ Entry_d M i x F ∧ Candidate_d M w S E i F x := by
    rcases (both x).mp h with old | new
    · exact Or.inl old
    obtain_dep ⟨i, ix⟩ := (image x).mp new
    have hi := fn.input_mem_of_pairMember ix
    exact (step i hi x ix).1.imp_right (fun req => ⟨i, hi, ix, req⟩)
  have hit : OneHit_d pairs w A := by
    intro R pos
    obtain_dep ⟨T, cut⟩ := KP.intersection_exists_d kp W R
    have td := (all T).mpr (fun t ht => ((cut t).mp ht).1)
    have edge j m (hj : M.mem j w) (hm : M.mem m w) : Entry_d M j m T ↔ Entry_d M j m R := by
      constructor
      · rintro ⟨t, code, h⟩
        exact ⟨t, code, ((cut t).mp h).2⟩
      rintro ⟨t, code, h⟩
      exact ⟨t, code, (cut t).mpr ⟨(prod t).mpr ⟨j, hj, m, hm, code⟩, h⟩⟩
    obtain_dep ⟨i, hi, ti⟩ := enum.1.2.2 T td
    obtain_dep ⟨H, rest⟩ := ZF.exists_restriction zf pairs F i
    have seq := rest.isSetFunctionFromTo fn (one.1.transitive.memberSubset hi)
    obtain_dep ⟨L, prev⟩ := ZF.exists_range_of_setFunction zf pairs seq.1 seq.2.1
    have small := small_range Z (hw.isOrdinal kp) ((one.2 i (one.1.mem hi)).mp hi) seq.1 seq.2.1 prev
    obtain_dep ⟨C, join⟩ := KP.exists_unionOfTwo kp S L
    have ca : M.MemberSubset C A := by
      intro y hy
      rcases (join y).mp hy with old | old
      · exact (both y).mpr (Or.inl old)
      obtain_dep ⟨j, jy⟩ := (prev y).mp old
      exact (both y).mpr (Or.inr ((image y).mpr ⟨j, ((rest.2 j y).mp jy).2⟩))
    obtain_dep ⟨Y, big, good, out⟩ :=
      diagonal Z hw pos ca (ZF.countable_union_two_l pairs zf hw count small join)
    have req : Candidate_d M w S E i F Y := by
      refine ⟨big, fun a ha => out a ((join a).mpr (.inl ha)), fun j ji a ja => ?_,
        T, ti, fun j hj k hk => ?_⟩
      · exact out a ((join a).mpr (.inr ((prev a).mpr ⟨j, (rest.2 j a).mpr ⟨ji, ja⟩⟩)))
      obtain_dep ⟨m, hm, km, my, jm⟩ := good j hj k hk
      exact ⟨m, hm, km, my, (edge j m hj hm).mpr jm⟩
    obtain_dep ⟨X, _, ix⟩ := fn.2.2 i hi
    obtain_dep ⟨_, _, _, V, vi, ok⟩ := (step i hi X ix).2 ⟨Y, (power Y).mpr big.1, req⟩
    have same := enum.2 V T i vi ti
    subst V
    refine ⟨X, (both X).mpr (.inr ((image X).mpr ⟨i, ix⟩)), fun j hj k hk => ?_⟩
    obtain_dep ⟨m, hm, km, mx, jm⟩ := ok j hj k hk
    exact ⟨m, hm, km, mx, (edge j m hj hm).mp jm⟩
  refine ⟨A, ⟨⟨f, ⟨inj.1.1, inj.1.2.1, ?_⟩, inj.2⟩, ?_, ?_,
    fun _ h => maximal_of_one_hit Z hw hit h⟩, hit⟩
  · intro j hj
    obtain_dep ⟨a, _, ja⟩ := inj.1.2.2 j hj
    exact ⟨a, (both a).mpr (.inl ((ran a).mpr ⟨j, ja⟩)), ja⟩
  · intro a ha
    rcases row a ha with old | ⟨_, _, _, req⟩
    · exact fam.2.1 a (sb a old)
    exact req.1
  intro x hx y hy overlap
  rcases row x hx with xs | ⟨i, hi, ix, req⟩
  · rcases row y hy with ys | ⟨_, _, _, other⟩
    · exact fam.2.2.1 x (sb x xs) y (sb y ys) overlap
    exact (other.2.1 x xs (meets_swap overlap)).elim
  rcases row y hy with ys | ⟨j, hj, jy, other⟩
  · exact (req.2.1 y ys overlap).elim
  rcases one.1.wellOrder.linear.compare i hi j hj with eq | ij | ji
  · exact fn.1.2 j x y (Z.1.eq_of_same_members i j eq ▸ ix) jy
  · exact (other.2.2.1 i ij x ix (meets_swap overlap)).elim
  exact (req.2.2.1 j ji y jy overlap).elim

end Mad

end InfinitaryCombinatorics.CountableSupport
