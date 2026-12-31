import MadBlockCode
import BlockLimit
import MadBlockImage

/-! Uniform gaps at limit stages of finite support iterations. -/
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

def Property (N : Structure.{u}) (C : N.Models ZFC) : N.Domain → N.Domain → Prop :=
  Protected_d (pairing C)

noncomputable def formula : Formula 1 2 := protected_m (.bound 1) .newest

theoremₛ read (N : Structure.{u}) (C : N.Models ZFC) (η : Env N 2) :
    Formula.satisfies η formula ↔ Property N C (η.bound 1) (η.bound 0) :=
  protected_sat_l (pairing C) C.1 η (.bound 1) .newest

theorem closed : formula.FreeClosed := protected_m_freeClosed _ _ rfl rfl

variable {U : M.Domain → Prop}
local_alias "cut" => fun p => M.mem p B ∧ U p
local_alias "early" => extension_l M zf B R B (fun p => M.mem p B ∧ U p)
local_alias "later" => extension_l M zf D V D U
local_alias "atRow" => Miller.CheckedAt Z Property w A b

theoremₛ checked_iff (base : M.mem b D) (ez : (later).Models ZFC)
    (e : M.Domain → (later).Domain)
    (chk : ∀ a s, Check_d M b a s → Qval_d M D V D U s (e a)) :
    atRow D V U ↔ Protected_d (pairing ez) (e w) (e A) := by
  refine ⟨?_,fun h => ⟨ez,e,chk,h⟩⟩
  rintro ⟨_,i,ci,thin⟩
  have eq : i = e := by
    funext a
    obtain_dep ⟨s,hs,_⟩ := zf_check_l M zf base a
    exact qval_unique_l (ci a s hs) (chk a s hs)
  subst i
  exact thin


/-- At an uncountable-cofinality limit the omitted finite blocks
have a name in a prefix, even if the exceptional subfamily does not. -/
theoremₛ high (hw : M.IsOmega w) (sys : Row_system_d pairs δ F K b)
    (support : Row_system_supp_d pairs true w F) (pr : Proper_d pairs w D V D)
    (lim : BoundedLimit Z w γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (prev : Miller.Before Z Property w A b F K U γ) : atRow D V U := by
  obtain_dep ⟨W,blocks,count⟩ := space Z hw
  obtain_dep ⟨ez,e,chk,all,inj,nat,capture⟩ := read_with_cover Z hw count sys support pr lim hd hv gen
  refine ⟨ez,e,chk,?_⟩
  intro Y sub bad
  by_cases some : ∃ a, a ∈ Y
  · obtain_dep ⟨T,tw,live,miss⟩ := omitted ez nat (image_space Z ez e inj all hw nat blocks) some bad
    obtain_dep ⟨α,B,R,r,ha,hb,hr,pre,nr,val⟩ := capture T tw
    have st := sys.stages α B R hb hr
    have link := sys.links α γ B R D V hb hr hd hv (lim.1.1.transitive.memberSubset ha)
    obtain_dep ⟨j,h⟩ := prefix_model Z st.order (sys.stages γ D V hd hv).order link gen
    obtain_dep ⟨p,hp⟩ := pre.inhabited
    have gb := pre.upward p b hp st.base (st.top p (pre.proper p hp).1)
    obtain_dep ⟨i,ci,full,mono⟩ := check_map_l st.order zf pre gb
    have comm a : j (i a) = e a := by
      obtain_dep ⟨s,cs,_⟩ := zf_check_l M zf st.base a
      exact qval_unique_l (h.names _ _ (ci a s cs)) (chk a s cs)
    have earlyNat := image_omega_kp_l i mono full zf (ZF.modelsKP (ZFC.models_zf_l h.zfc)) hw
    obtain_dep ⟨t,vt⟩ := name_value_l (R := R) (z := B) (U := cut) nr
    have same := qval_unique_l (h.names t r vt) val
    have old := (checked_iff Z st.base h.zfc i ci).mp (prev α ha B R hb hr)
    rw [← same] at tw live miss
    rw [← comm w] at live ⊢
    rw [← comm W] at tw
    rw [← comm A] at live sub
    exact from_code h.zfc ez j h.injective h.full earlyNat
      (image_space Z h.zfc i mono full hw earlyNat blocks) old sub tw live miss
  exact ZF.exists_inclusionInjection (ZFC.models_zf_l ez) (pairing ez) (fun a ha => (some ⟨a,ha⟩).elim)

/-- At cofinality ω reuse the trace decomposition from simultaneous
splitting. Each finite avoidance list of a prefix remains finite in
the final extension. Each single endpoint reflects to the prefix. -/
theoremₛ low (hw : M.IsOmega w) (sys : Row_system_d pairs δ F K b)
    (support : Row_system_supp_d pairs false w F) (cf : M.IsCofinality pairs w γ)
    (hd : Entry_d M γ D F) (hv : Entry_d M γ V K) (gen : Generic_d M D V D U)
    (prev : Miller.Before Z Property w A b F K U γ) : atRow D V U := by
  have st := sys.stages γ D V hd hv
  obtain_dep ⟨p,hp⟩ := gen.inhabited
  have gb := gen.upward p b hp st.base (st.top p (gen.proper p hp).1)
  obtain_dep ⟨e,chk,all,inj⟩ := check_map_l st.order zf gen gb
  have ez := preserves_zfc_l st.order Z gen
  refine ⟨ez,e,chk,?_⟩
  intro Y sub bad
  apply BlockSplitting.countable_by_rows Z hw sys support cf hd hv gen ez e chk all inj sub
  intro α ha B R hb hr j h i ci comm Q subQ inc
  have old := (checked_iff Z (sys.stages α B R hb hr).base h.zfc i ci).mp (prev α ha B R hb hr)
  rw [← comm w,← comm A] at bad
  exact old Q subQ (reflect_gaps h.zfc ez j h.injective h.full bad inc)

end Mad.Blocks

end InfinitaryCombinatorics.CountableSupport
