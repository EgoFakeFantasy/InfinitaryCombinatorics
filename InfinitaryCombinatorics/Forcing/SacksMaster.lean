import InfinitaryCombinatorics.Forcing.Master
import InfinitaryCombinatorics.Forcing.SacksFusion

/-! The fusion condition may lie outside the trace. Every node
used for meeting a dense set stays inside it. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

theorem Sacks.properOnClub : ProperOnClub Sacks.Poset := by
  obtain ⟨split,sub,apart⟩ := Sacks.splitting_rule
  apply ProperOnClub.of_meeting (K := fun r => range (split r)) (fun r => countable_range _)
  intro M _ cl p hp g le keep
  obtain ⟨q,l,level⟩ := Sacks.fusion_in split sub apart
    (fun r hr b => cl r hr (mem_range_self b)) hp g le keep
  refine ⟨q,l,fun n r rq => ?_⟩
  obtain ⟨v,inside,cover⟩ := level n
  obtain ⟨s,sr,b,hb⟩ := cone_le_iSup_iff.mp cover r rq
  refine ⟨v b,inside b,cone_compat.mp ?_⟩
  exact fun e => cone_pos s (bot_unique ((le_inf (cone_mono sr) hb).trans_eq e))

end InfinitaryCombinatorics.Forcing
