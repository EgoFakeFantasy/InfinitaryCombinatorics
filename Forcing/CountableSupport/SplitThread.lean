import SplitStart
import RequestDensity

namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω χ I N b F T δ γ X P D V p A H J E L : M.Domain}

/-- Build the serial system from the proper interval property at
strict prefixes and the uniform two-colour transitions. -/
theorem split_serial (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sys : Row_system_d pairs δ F T b) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (hull : Hsub_d pairs ω χ I N) (fn : M.mem F N) (tn : M.mem T N) (bn : M.mem b N)
    (power : M.IsPowerSetOf P ω) (trace : Traced M N b P)
    (splits : ∀ Y, M.mem Y N → InfiniteReal_d M ω Y → Split_d M ω Y X)
    (intervals : SplitIntervals Z ω b F T γ N X)
    (cof : M.IsCofinalOrdinalSequence pairs A ω γ) (an : M.mem A N) (wn : M.mem ω N)
    (hp : M.mem p D) (pn : M.mem p N) (moves : SplitMoves Z ω b F T γ D V H p J N X)
    (seq : M.IsSetFunctionFromTo pairs E ω L)
    (tasks : ∀ k Y, Entry_d M k Y E → ∀ r, M.mem r Y ↔ M.mem r D ∧ SplitTask_d M ω H V p X J k r) :
    Serial Z ω b F T γ D V E := by
  have weak : M.IsCofinalNondecreasingOrdinalSequence pairs A ω γ :=
    ⟨cof.1, ⟨cof.isIncreasing.1, fun i hi j hj ij a c ia jc =>
      .inr (cof.isIncreasing.2 i hi j hj ij a c ia jc)⟩, cof.2.2⟩
  have f := weak.isSetFunctionFromTo
  have idx i a (edge : Entry_d M i a A) : M.mem a N :=
    hull_lookup Z hull f.1 an (hull_nat Z hull wn i (f.input_mem_of_pairMember edge)) edge
  obtain_dep ⟨w, cw, _⟩ := zf_check_l M zf (sys.stages γ D V hd hv).base ω
  obtain_dep ⟨x, cx, _⟩ := zf_check_l M zf (sys.stages γ D V hd hv).base X
  have hw := hull.1
  obtain_dep ⟨o, empty, ho⟩ := hw.1.1
  have eq := Z.1.eq_of_same_members o b
    (fun i => iff_of_false (empty i) (sys.empty i))
  obtain_dep ⟨a, ha, ba⟩ := f.2.2 b (eq ▸ ho)
  have init := split_start Z enum onto sys hd hv hull fn tn bn power trace splits intervals
    ha (idx b a ba) ba hp pn cw cx
  refine ⟨A, N, weak, 3, (((Definable.nilEnv b).push x).push w).push p, splitInvariant,
    SplitThread_d (n := 0) pairs splitFormula (Definable.nilEnv b) F T b D V N A p w x,
    invariant_law Z F T b D V N A E p w x, ?_, init, ?_⟩
  · rintro i y ⟨α, B, R, ia, hb, hr, st, _⟩
    exact ⟨α, B, R, ia, hb, hr, st⟩
  rintro i j y hi ij ⟨α, B, R, ia, hb, hr, st, extra⟩
  obtain_dep ⟨l, il, hl⟩ := hw.1.2 i hi
  have same := Z.1.eq_of_same_members l j (fun t => (il t).trans (ij t).symm)
  have hj : M.mem j ω := same ▸ hl
  obtain_dep ⟨β, bg, jb⟩ := f.2.2 j hj
  obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z sys hd bg
  obtain_dep ⟨W, _, iw⟩ := seq.2.2 i hi
  have ab := (cof.1.1.mem bg).transitive.memberSubset
    (cof.isIncreasing.2 i hi j hj ij.predecessor_mem α β ia jb)
  have ai := idx i α ia
  have bj := idx j β jb
  have first := sys.links α β B R C S hb hr hc hs ab
  have last := sys.links β γ C S D V hc hs hd hv (cof.1.1.transitive.memberSubset bg)
  obtain_dep ⟨z, next, guard', move⟩ := advance_split_state Z enum onto hull bj ab
    (sys.stages α B R hb hr) (sys.stages β C S hc hs) (sys.stages γ D V hd hv).order
    first last cw cx (intervals α B R β C S ai bj bg ab hb hr hc hs) (tasks i W iw)
    (moves α B R (f.output_mem_of_pairMember ia) ai hb hr) st extra
  exact ⟨z, ⟨β, C, S, jb, hc, hs, next, guard'⟩,
    j, α, B, R, β, C, S, W, ij, ia, jb, hb, hr, hc, hs, iw, move⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
