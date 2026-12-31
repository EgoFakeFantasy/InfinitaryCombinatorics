import BaseAdvance
import BaseStart
import UniformMoves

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

variable {ω A b δ F T γ D V H K p a B₀ R₀ χ I N X m τ y₀ Q E L : M.Domain}

def BaseBefore (ω A b F T γ : M.Domain) : Prop :=
  ∀ i, M.mem i γ → ∀ B R, Entry_d M i B F → Entry_d M i R T →
    ∀ G, Generic_d M B R B G → Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b B R G

theorem base_serial (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (sys : Row_system_d pairs δ F T b) (hd : Entry_d M γ D F) (hv : Entry_d M γ V T)
    (hull : Hsub_d pairs ω χ I N) (closed : SpliceClosed M γ D N)
    (pil : ∀ β, M.mem β N → Row_pil_stage_d pairs F T b N β)
    (cof : M.IsCofinalOrdinalSequence pairs Q ω γ) (qn : M.mem Q N) (wn : M.mem ω N)
    (ha : M.mem a γ) (ba : Entry_d M b a Q) (hb₀ : Entry_d M a B₀ F) (hr₀ : Entry_d M a R₀ T)
    (before : BaseBefore Z ω A b F T γ)
    (hp : M.mem p D) (bits : Bits M ω D V H K) (xa : M.mem X A)
    (moves : UniformMoves Z ω A b F T γ D V H p a N X)
    (code : KPair_d M y₀ m τ) (check : Check_d M b p τ)
    (state : Row_pr_state_d pairs a B₀ R₀ b D N y₀)
    (start : ∀ U, Generic_d M B₀ R₀ B₀ U → U m →
      Miller.CheckedAt Z (fun _ C => PBase_d (pairing C)) ω A b B₀ R₀ U →
        Active M B₀ D V U p ∧ Possible M ω B₀ D V H p X U)
    (seq : M.IsSetFunctionFromTo pairs E ω L)
    (tasks : ∀ k Y, Entry_d M k Y E → ∀ r, M.mem r Y ↔ M.mem r D ∧ InitialBits_d M V H p X k r) :
    Serial Z ω b F T γ D V E := by
  have weak : M.IsCofinalNondecreasingOrdinalSequence pairs Q ω γ :=
    ⟨cof.1, ⟨cof.isIncreasing.1, fun i hi j hj ij u v iu jv =>
      .inr (cof.isIncreasing.2 i hi j hj ij u v iu jv)⟩, cof.2.2⟩
  have f := weak.isSetFunctionFromTo
  have idx i α (edge : Entry_d M i α Q) : M.mem α N :=
    hull_lookup Z hull f.1 qn (hull_nat Z hull wn i (f.input_mem_of_pairMember edge)) edge
  obtain_dep ⟨W, funW, tables⟩ := row_tables Z sys hd ω A V H
  obtain_dep ⟨J₀, aj, table₀⟩ := tables a ha B₀ R₀ hb₀ hr₀
  have term := sys.stages γ D V hd hv
  have init := base_start Z enum onto (sys.stages a B₀ R₀ hb₀ hr₀) term.order (term.top p hp)
    table₀ hp xa code check state start
  refine ⟨Q, N, weak, 3, (((Definable.nilEnv b).push X).push p).push W, baseInvariant,
    BaseThread_d pairs F T b D V N Q W p X, base_invariant_law Z F T b D V N Q E W p X, ?_,
    ⟨y₀, a, B₀, R₀, J₀, ba, hb₀, hr₀, aj, state, init⟩, ?_⟩
  · rintro i y ⟨α, B, R, J, ia, hb, hr, _, st, _⟩
    exact ⟨α, B, R, ia, hb, hr, st⟩
  rintro i j y hi ij ⟨α, B, R, J, ia, hb, hr, αJ, st, extra⟩
  obtain_dep ⟨l, il, hl⟩ := hull.1.1.2 i hi
  have same := Z.1.eq_of_same_members l j (fun t => (il t).trans (ij t).symm)
  have hj : M.mem j ω := same ▸ hl
  obtain_dep ⟨β, bg, jb⟩ := f.2.2 j hj
  obtain_dep ⟨C, S, hc, hs⟩ := prefix_rows Z sys hd bg
  obtain_dep ⟨Y, _, iy⟩ := seq.2.2 i hi
  have ag := f.output_mem_of_pairMember ia
  have aa : M.MemberSubset a α := by
    by_cases nonempty : ∃ t, M.mem t i
    · have bi := ((hull.1.isOrdinal kp).mem hi).empty_mem_of_nonempty kp nonempty sys.empty
      exact (cof.1.1.mem ag).transitive.memberSubset
        (cof.isIncreasing.2 b (f.input_mem_of_pairMember ba) i hi bi a α ba ia)
    have eq := Z.1.eq_of_same_members i b (fun t =>
      iff_of_false (fun h => nonempty ⟨t, h⟩) (sys.empty t))
    subst i
    rw [f.1.2 b a α ba ia]
    exact fun _ h => h
  have ab := (cof.1.1.mem bg).transitive.memberSubset
    (cof.isIncreasing.2 i hi j hj ij.predecessor_mem α β ia jb)
  have ai := idx i α ia
  have bj := idx j β jb
  obtain_dep ⟨J', αJ', tab⟩ := tables α ag B R hb hr
  have eq := funW.2 α J J' αJ αJ'
  subst J'
  obtain_dep ⟨P, βP, tab'⟩ := tables β bg C S hc hs
  have first := sys.links α β B R C S hb hr hc hs ab
  have last := sys.links β γ C S D V hc hs hd hv (cof.1.1.transitive.memberSubset bg)
  obtain_dep ⟨z, next, guard', move⟩ := advance_base_state Z enum onto hull bj bg ab
    (sys.stages α B R hb hr) (sys.stages β C S hc hs) term.order first last closed bits tab tab' xa hp
    (pil β bj α B R C S ai ab hb hr hc hs) (before α ag B R hb hr) (tasks i Y iy)
    (fun m ms G g gm kept r rn rd rp can =>
      moves α B R β C S ag ai bg bj aa ab hb hr hc hs m ms G g gm kept r rn rd rp can i hi) st extra
  exact ⟨z, ⟨β, C, S, P, jb, hc, hs, βP, next, guard'⟩,
    j, α, B, R, β, C, S, Y, ij, ia, jb, hb, hr, hc, hs, iy, move⟩
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
