import ContinuationStep

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

variable {ω A b δ F T γ D V H K p α : M.Domain}

/-- The cut and the colour are fixed. The base member may depend on
the pair of rows, the earlier generic and the active condition r. -/
def MovesOnTail (ω A b F T γ D V H p α : M.Domain) : Prop :=
  ∀ i B R j C S, M.mem i γ → M.mem j γ → M.MemberSubset α i → M.MemberSubset i j →
    Entry_d M i B F → Entry_d M i R T → Entry_d M j C F → Entry_d M j S T →
    ∀ U, Generic_d M B R B U →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b B R U →
      ∀ r, Active M B D V U r → Entry_d M r p V →
        ∃ X, M.mem X A ∧ ∀ k, M.mem k ω → Move Z ω A b B C S D V H r X k U

theorem stable_moves (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F T b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (bits : Bits M ω D V H K) (hp : M.mem p D)
    (stable : Stable Z ω A b F T γ D V H p α) :
    MovesOnTail Z ω A b F T γ D V H p α := by
  intro i B R j C S hi hj ai ij hb hr hc hs U gen kept r active rp
  obtain_dep ⟨Y, ya, poss⟩ := stable i B R hi ai hb hr U gen kept r active rp
  have ord := sys.conditions.1.mem ((sys.conditions.2.2 γ).mpr ⟨D, hd⟩)
  have L := (sys.stages γ D V hd hv).order
  have first := sys.links i j B R C S hb hr hc hs ij
  have last := sys.links j γ C S D V hc hs hd hv (ord.transitive.memberSubset hj)
  have late := stable j C S hj (fun x hx => ij x (ai x hx)) hc hs
  obtain_dep ⟨X, xa, _, moves⟩ := move_family Z enum onto hw
    (sys.stages i B R hb hr) (sys.stages j C S hc hs) first last L gen bits kept
    (fun G g base q hq qr => late G g base q hq (L.trans q r p hq.1 active.1 hp qr rp)) ya poss
  exact ⟨X, xa, moves⟩

/-- No input continuation tables, candidate lists or chosen side are
needed. The statement concerns pairs of rows, before master fusion. -/
theorem moves_on_tail (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (sys : Row_system_d pairs δ F T b)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V T) (start : M.mem b γ)
    (bits : Bits M ω D V H K) (hp : M.mem p D) (A : M.Domain) :
    ∃ q α, M.mem q D ∧ Entry_d M q p V ∧ M.mem α γ ∧
      (MovesOnTail Z ω A b F T γ D V H q α ∨ MovesOnTail Z ω A b F T γ D V K q α) := by
  obtain_dep ⟨q, i, hq, qp, hi, side⟩ := stabilize Z hw sys hd hv start bits hp A
  exact ⟨q, i, hq, qp, hi, side.imp (stable_moves Z enum onto hw sys hd hv bits hq)
    (stable_moves Z enum onto hw sys hd hv bits.flip hq)⟩

end RowQuotient

end InfinitaryCombinatorics.CountableSupport
