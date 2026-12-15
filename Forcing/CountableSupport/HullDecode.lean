import HullWindows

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

variable {ω A α B R b β C S D V H K J p F W n L X χ I P N : M.Domain} {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- A ground set together with the check graph needed for the
ground trace of the lifted hull. -/
def Traced (M : Structure.{u}) (N b A : M.Domain) : Prop :=
  M.mem A N ∧ ∃ J t, M.mem J N ∧ Check_graph_d M b J ∧ Entry_d M A t J

theorem traced_mem (hull : Hsub_d pairs ω χ I N) (row : Row_stage_d M α B R b)
    (bn : M.mem B N) (rn : M.mem R N) (trace : Traced M N b A)
    (gen : Generic_d M B R B U) {m} (master : Mstr_d M B R B N m) (gm : U m)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {x} (hx : M.mem x A) (lift : Ng_mem_d M B R B U N (e x)) : M.mem x N := by
  obtain_dep ⟨an, T, t, tn, graph, at'⟩ := trace
  obtain_dep ⟨hw, reg, lt, hh, _, _, _, _, _, model, sub, elem⟩ := hull
  have gb := gen.upward m b gm row.base (row.top m master.1)
  obtain_dep ⟨y, yn, _, eq⟩ := (ng_ground_trace_l Z hw reg lt hh model.2 sub elem
    row.order gen bn rn bn tn an graph at' gb master gm e chk (e x)).mp
      ⟨lift, (full A _).mpr ⟨x, hx, rfl⟩⟩
  exact inj eq ▸ yn

/-- Unlike a move in a single quotient, both chosen conditions must
be available in the original elementary submodel. -/
def HullMove (ω A b B C S D V H N p X k : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∃ n q u, M.mem q N ∧ M.mem u N ∧ M.mem n ω ∧ M.mem k n ∧
    Active M B D V U q ∧ Entry_d M q p V ∧
    (∀ i, M.mem i n → M.mem i X → Entry_d M i q H) ∧
    Active M B C S U u ∧ (∀ x, M.mem x C → Entry_d M q x V → Entry_d M u x S) ∧
    ∀ G, Generic_d M C S C G → G u →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
      Active M C D V G q ∧ Possible M ω C D V H q X G

theorem decode_move (hull : Hsub_d pairs ω χ I N) (row : Row_stage_d M α B R b)
    (bn : M.mem B N) (rn : M.mem R N) {Y} (prod : M.IsCartesianProduct pairs Y D D)
    (trace : Traced M N b Y) (sub : M.MemberSubset C D)
    (gen : Generic_d M B R B U) {m} (master : Mstr_d M B R B N m) (gm : U m)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {G : (later).Domain} (filter : ∀ z, z ∈ G ↔ ∃ x, U x ∧ e x = z)
    (bits : Bits M ω D V H K) (table : Continuations Z ω A C S b D V H J)
    {k} (hn : M.mem n ω) (kn : M.mem k n)
    (cap : ∀ i, M.mem i L ↔ M.mem i n ∧ M.mem i X)
    (tail : ∀ i, M.mem i X → ¬ M.mem i n → M.mem i W)
    {z} (lift : Ng_mem_d M B R B U N z)
    (ans : AnswerAt_d (later) (e A) (e B) (e C) (e S) (e D) (e V) (e H) (e J) (e p)
      G (e W) (e n) (e L) z) :
    HullMove Z ω A b B C S D V H N p X k U := by
  have ext := extension_ext_l row.order zf gen
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ext
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  obtain_dep ⟨r, rd, v, vc, pair, active, cover, live, bound, W', wa, keep, s, sc, vs, y, cy, ys⟩ := ans
  obtain ⟨q, qd, rfl⟩ := (full D r).mp rd
  obtain ⟨u, uc, rfl⟩ := (full C v).mp vc
  obtain ⟨T, ta, rfl⟩ := (full A W').mp wa
  obtain ⟨t, tc, rfl⟩ := (full C s).mp sc
  obtain_dep ⟨x, code⟩ := (pairs).total q u
  have zx := kpair_unique_l (later) ext pair (image_kpair_l e full code)
  have xn := traced_mem Z hull row bn rn trace gen master gm e chk full inj
    ((prod x).mpr ⟨q, qd, u, sub u uc, code⟩) (zx ▸ lift)
  obtain ⟨qn, un⟩ := hull_coords Z hull xn code
  have hit i hi ix := (edge i q H).mpr (cover.2 _ (mem.mpr ((cap i).mpr ⟨hi, ix⟩)))
  have below a ha qa := (edge u a S).mpr (bound _ (mem.mpr ha) ((edge q a V).mp qa))
  refine ⟨n, q, u, qn, un, hn, kn, (accepted_iff Z ext e full inj filter D V q).mp ⟨rd, active⟩,
    (edge q p V).mpr cover.1, hit, (accepted_iff Z ext e full inj filter C S u).mp ⟨vc, live⟩,
    below, fun G' g gu kept => ⟨⟨qd, fun a ha qa => g.upward u a gu ha (below a ha qa)⟩, ?_⟩⟩
  obtain_dep ⟨l, cl⟩ := (pairs).total q T
  have eq := kpair_unique_l (later) ext cy (image_kpair_l e full cl)
  have poss := (table q T l qd ta cl G' g).mp
    ⟨t, g.upward u t gu tc ((edge u t S).mpr vs), (edge l t J).mpr (eq ▸ ys)⟩ kept
  exact retain bits qd hit (fun i ix late => mem.mp
    (keep _ (mem.mpr (tail i ix late)) (fun h => late (mem.mp h)))) qd (bits.refl q qd) poss
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
