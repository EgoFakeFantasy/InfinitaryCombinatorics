import CheckedZero
import OmegaSplitLimit
import MillerPPoint

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace Miller

variable (P : ∀ N : Structure.{u}, N.Models ZFC → N.Domain → N.Domain → Prop)
    (φ : Formula 1 2)
    (read : ∀ (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2),
      Formula.satisfies η φ ↔ P N C (η.bound 1) (η.bound 0))

variable {ω X b δ F K γ D V : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf D V D U

variable {ρ : Env M 0}
local_alias "iter" => Row_iteration_d pairs true ω b (successor (Definable.nameSchema formula)) ρ δ F K

/-- A local limit obligation. The induction hypothesis covers *every*
strict prefix of this very generic. -/
def LimitStep (ω X b F K : M.Domain) (L : M.Domain → Prop) : Prop :=
  ∀ i B R, Entry_d M i B F → Entry_d M i R K → L i →
    ∀ G, Generic_d M B R B G → Before Z P ω X b F K G i → CheckedAt Z P ω X b B R G

theorem Before.cofinal {i B} (sys : Row_system_d pairs δ F K b) (hb : Entry_d M i B F)
    (before : Before Z P ω X b F K U i) :
    ∀ α, M.mem α i → ∃ a C S, M.mem a i ∧ M.MemberSubset α a ∧
      Entry_d M a C F ∧ Entry_d M a S K ∧
      CheckedAt Z P ω X b C S (fun p => M.mem p C ∧ U p) := by
  intro α ha
  obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z sys hb ha
  exact ⟨α, C, S, ha, fun _ h => h, hc, hs, before α ha C S hc hs⟩

include read in
/-- Propagate a first-order preservation theorem through the actual
Miller rows. Successor, bounded-subset limit and countable-cofinality
limit arguments can use different preservation mechanisms. -/
theorem checked_iteration_for (closed : φ.FreeClosed) (hw : M.IsOmega ω)
    (sys : Row_system_d pairs δ F K b) (initial : P M Z ω X)
    (succ : ∀ i j C S B R, M.SuccessorOf i j → Entry_d M j C F → Entry_d M j S K →
      Entry_d M i B F → Entry_d M i R K → ∀ G, Generic_d M B R B G →
      CheckedAt Z P ω X b C S (fun p => M.mem p C ∧ G p) → CheckedAt Z P ω X b B R G)
    (high : LimitStep Z P ω X b F K (BoundedLimit Z ω))
    (low : LimitStep Z P ω X b F K
      (fun i => (i = γ ∨ M.mem i γ) ∧ M.IsCofinality pairs ω i))
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z P ω X b D V U := by
  have ord i B (hb : Entry_d M i B F) :=
    sys.conditions.1.mem ((sys.conditions.2.2 i).mpr ⟨B, hb⟩)
  have advance i (le : i = γ ∨ M.mem i γ) B R (hb : Entry_d M i B F) (hr : Entry_d M i R K) G
      (g : Generic_d M B R B G) (ih : Before Z P ω X b F K G i) :
      CheckedAt Z P ω X b B R G := by
    rcases (ord i B hb).classify Z.1 with zero | ⟨j, _, h⟩ | lim
    · exact checked_zero Z P φ read zero (sys.stages i B R hb hr) g initial
    · obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z sys hb h.predecessor_mem
      exact succ i j C S B R h hc hs hb hr G g (ih j h.predecessor_mem C S hc hs)
    by_cases count : M.IsCofinality pairs ω i
    · exact low i B R hb hr ⟨le, count⟩ G g ih
    exact high i B R hb hr (bounded_limit_of_not_omega Z hw lim count) G g ih
  apply advance γ (Or.inl rfl) D V hd hv U gen
  apply checked_induction Z P φ read closed sys (ord γ D hd) hd hv gen
  intro i hi B R hb hr g ih
  apply advance i (Or.inr hi) B R hb hr _ g
  intro j ji C S hc hs
  have link := sys.links j i C S B R hc hs hb hr ((ord i B hb).transitive.memberSubset ji)
  have eq : (fun p => M.mem p C ∧ M.mem p B ∧ U p) = (fun p => M.mem p C ∧ U p) := by
    funext p
    exact propext ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, link.mem p h.1, h.2⟩⟩
  rw [eq]
  exact ih j ji C S hc hs

include read in
theorem checked_iteration (closed : φ.FreeClosed) (hw : M.IsOmega ω)
    (it : iter) (initial : P M Z ω X)
    (succ : ∀ i j C S B R, M.SuccessorOf i j → Entry_d M j C F → Entry_d M j S K →
      Entry_d M i B F → Entry_d M i R K → ∀ G, Generic_d M B R B G →
      CheckedAt Z P ω X b C S (fun p => M.mem p C ∧ G p) → CheckedAt Z P ω X b B R G)
    (high : LimitStep Z P ω X b F K (BoundedLimit Z ω))
    (low : LimitStep Z P ω X b F K
      (fun i => (i = γ ∨ M.mem i γ) ∧ M.IsCofinality pairs ω i))
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z P ω X b D V U :=
  checked_iteration_for Z P φ read closed hw it.1 initial succ high low hd hv gen

theorem omega_split_iteration (hw : M.IsOmega ω) (it : iter)
    (family : OmegaSplit_d M ω X)
    (low : LimitStep Z (fun N _ => OmegaSplit_d N) ω X b F K
      (fun i => (i = γ ∨ M.mem i γ) ∧ M.IsCofinality pairs ω i))
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun N _ => OmegaSplit_d N) ω X b D V U := by
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  apply checked_iteration Z _ (omegaSplit_m (.bound 1) .newest)
    (fun N C η => omegaSplit_sat_l N C.1 η (.bound 1) .newest)
    (omegaSplit_m_freeClosed _ _ rfl rfl) hw it family _ _ low hd hv gen
  · intro i j C S B R h hc hs hb hr G g
    exact omega_split_successor Z hw it h hc hs hb hr g
  intro i B R hb hr lim G g ih
  exact omega_split_limit_bounded Z hw rule pr it lim hb hr g family.1
    (Before.cofinal Z _ it.1 hb ih)

theorem pbase_iteration (hw : M.IsOmega ω) (it : iter)
    (family : PBase_d pairs ω X)
    (low : LimitStep Z (fun _ C => PBase_d (pairing C)) ω X b F K
      (fun i => (i = γ ∨ M.mem i γ) ∧ M.IsCofinality pairs ω i))
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun _ C => PBase_d (pairing C)) ω X b D V U := by
  obtain ⟨rule, pr⟩ := rules Z hw (Definable.factor Z formula presentation.projections ρ)
  apply checked_iteration Z _ (pBase_m (.bound 1) .newest)
    (fun _ C η => pBase_sat_l (pairing C) C.1 η (.bound 1) .newest)
    (pBase_m_freeClosed _ _ rfl rfl) hw it family _ _ low hd hv gen
  · intro i j C S B R h hc hs hb hr G g
    exact pbase_successor Z hw it h hc hs hb hr g
  intro i B R hb hr lim G g ih
  exact pbase_limit_bounded Z hw rule pr it lim hb hr g family
    (Before.cofinal Z _ it.1 hb ih)

/-- Finite refers to the internal ω. This includes externally
nonstandard lengths and works for a cut of a longer iteration. -/
theorem finite_preservation {S} (hw : M.IsOmega ω) (it : iter) (finite : M.mem γ ω)
    (family : OmegaSplit_d M ω S) (base : PBase_d pairs ω X)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U) :
    CheckedAt Z (fun N _ => OmegaSplit_d N) ω S b D V U ∧
      CheckedAt Z (fun _ C => PBase_d (pairing C)) ω X b D V U := by
  have impossible i (h : (i = γ ∨ M.mem i γ) ∧ M.IsCofinality pairs ω i) : False := by
    have hi := h.1.elim (fun eq => eq.symm ▸ finite)
      (fun lt => (hw.isOrdinal kp).transitive γ finite i lt)
    obtain_dep ⟨_, seq⟩ := h.2.hasCofinalSequence
    exact KP.mem_irrefl_d kp i (hw.subset_limitOrdinal kp seq.isLimitOrdinal i hi)
  exact ⟨omega_split_iteration Z hw it family (fun i _ _ _ _ h => (impossible i h).elim) hd hv gen,
    pbase_iteration Z hw it base (fun i _ _ _ _ h => (impossible i h).elim) hd hv gen⟩

end Miller

end InfinitaryCombinatorics.CountableSupport
