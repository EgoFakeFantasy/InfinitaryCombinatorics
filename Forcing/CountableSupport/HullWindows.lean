import HullSchemas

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

theorem accepted_iff (ext : Extensional (later))
    (e : M.Domain → (later).Domain)
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {G : (later).Domain} (filter : ∀ z, z ∈ G ↔ ∃ x, U x ∧ e x = z)
    (D V q : M.Domain) :
    (e q ∈ e D ∧ Accepted_d (later) (e B) (e V) G (e q)) ↔ Active M B D V U q := by
  have edge := image_entry_iff_l e inj full (KP.exists_pair kp) ext
  apply and_congr (image_member_l e inj full)
  constructor
  · intro h x hx qx
    obtain ⟨s, gs, eq⟩ := (filter _).mp
      (h _ ((full B _).mpr ⟨x, hx, rfl⟩) ((edge q x V).mp qx))
    exact inj eq ▸ gs
  intro h z hz qz
  obtain ⟨x, hx, rfl⟩ := (full B z).mp hz
  exact (filter _).mpr ⟨x, h x hx ((edge q x V).mpr qz), rfl⟩

theorem fit_at (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (hw : M.IsOmega ω) (row : Row_stage_d M α B R b) (next : Row_stage_d M β C S b)
    (first : Row_link_d pairs α B R C S) (last : Row_link_d pairs β C S D V)
    (O : Cond_order_d M D V D) (gen : Generic_d M B R B U)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M B R B U s (e a))
    (full : ∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) (inj : Function.Injective e)
    {G : (later).Domain} (filter : ∀ z, z ∈ G ↔ ∃ x, U x ∧ e x = z)
    (ez : (later).Models ZFC) (base : PBase_d (pairing ez) (e ω) (e A))
    (table : Continuations Z ω A C S b D V H J)
    (stable : ∀ G, Generic_d M C S C G →
      Miller.CheckedAt Z (fun _ Y => PBase_d (pairing Y)) ω A b C S G →
      ∀ q, Active M C D V G q → Entry_d M q p V →
        ∃ X, M.mem X A ∧ Possible M ω C D V H q X G) (F : M.Domain) :
    ∃ W, Fit_d (later) (e ω) (e A) (e B) (e C) (e S) (e D) (e V) (e H) (e J) (e p) (e F) G W := by
  obtain_dep ⟨Q, act⟩ := carrier Z row gen e chk full inj D V
  obtain_dep ⟨P, active⟩ := carrier Z row gen e chk full inj C S
  obtain_dep ⟨T, rel⟩ := relation Z row gen e chk full inj C S D V J A
  obtain_dep ⟨L, seq, fit⟩ := next_windows Z enum onto hw row next first last O gen e full inj
    ez base act rel table stable
  have nat := image_omega_l (hEN := ez.1) e inj full zf (internal_foundation_l row.order zf gen)
    hw (fun W => KP.difference_exists_d (ZF.modelsKP (ZFC.models_zf_l ez)) W (e ω))
  have transfer (Y : (later).Domain) D V
      (law : ∀ z, z ∈ Y ↔ ∃ q, Active M B D V U q ∧ e q = z) z :
      z ∈ Y ↔ z ∈ e D ∧ Accepted_d (later) (e B) (e V) G z := by
    constructor
    · intro hz
      obtain ⟨q, hq, rfl⟩ := (law z).mp hz
      exact (accepted_iff Z ez.1 e full inj filter D V q).mpr hq
    intro hz
    obtain ⟨q, _, rfl⟩ := (full D z).mp hz.1
    exact (law _).mpr ⟨q, (accepted_iff Z ez.1 e full inj filter D V q).mp hz, rfl⟩
  refine fit_exists ez nat base (transfer Q D V act) (transfer P C S active) ?_ seq fit (e F)
  intro z y hz hy zy
  obtain ⟨q, _, rfl⟩ := (full D z).mp hz
  obtain ⟨Y, _, rfl⟩ := (full A y).mp hy
  exact (transfer_ready Z row gen e full inj active).mpr ((rel q Y).mp zy).2.2
end RowQuotient

end InfinitaryCombinatorics.CountableSupport
