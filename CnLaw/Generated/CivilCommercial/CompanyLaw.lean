import CnLaw.Generated.CivilCommercial.CompanyLaw.Part001
import CnLaw.Generated.CivilCommercial.CompanyLaw.Part002
import CnLaw.Generated.CivilCommercial.CompanyLaw.Part003

/-!
# CnLaw.Generated.CompanyLaw — 中华人民共和国公司法（自动生成结构骨架）

来源：`corpus/company_law.md`（对照 `lexifina/china-law`: `法律/公司法`）
共 266 条，490 款，170 项。
请勿手工修改本文件；更新请运行 `python scripts/build_skeleton.py`。
-/

namespace CnLaw.Generated.CompanyLaw
open CnLaw

def sections_chunk_0 : List Sec :=
  [sec_1, sec_2, sec_3, sec_4, sec_5, sec_6, sec_7, sec_8, sec_9, sec_10, sec_11, sec_12, sec_13, sec_14, sec_15, sec_16, sec_17, sec_18, sec_19, sec_20, sec_21, sec_22, sec_23, sec_24, sec_25, sec_26, sec_27, sec_28, sec_29, sec_30, sec_31, sec_32, sec_33, sec_34, sec_35, sec_36, sec_37, sec_38, sec_39, sec_40, sec_41, sec_42, sec_43, sec_44, sec_45, sec_46, sec_47, sec_48, sec_49, sec_50, sec_51, sec_52, sec_53, sec_54, sec_55, sec_56, sec_57, sec_58, sec_59, sec_60, sec_61, sec_62, sec_63, sec_64]

def sections_chunk_1 : List Sec :=
  [sec_65, sec_66, sec_67, sec_68, sec_69, sec_70, sec_71, sec_72, sec_73, sec_74, sec_75, sec_76, sec_77, sec_78, sec_79, sec_80, sec_81, sec_82, sec_83, sec_84, sec_85, sec_86, sec_87, sec_88, sec_89, sec_90, sec_91, sec_92, sec_93, sec_94, sec_95, sec_96, sec_97, sec_98, sec_99, sec_100, sec_101, sec_102, sec_103, sec_104, sec_105, sec_106, sec_107, sec_108, sec_109, sec_110, sec_111, sec_112, sec_113, sec_114, sec_115, sec_116, sec_117, sec_118, sec_119, sec_120, sec_121, sec_122, sec_123, sec_124, sec_125, sec_126, sec_127, sec_128]

def sections_chunk_2 : List Sec :=
  [sec_129, sec_130, sec_131, sec_132, sec_133, sec_134, sec_135, sec_136, sec_137, sec_138, sec_139, sec_140, sec_141, sec_142, sec_143, sec_144, sec_145, sec_146, sec_147, sec_148, sec_149, sec_150, sec_151, sec_152, sec_153, sec_154, sec_155, sec_156, sec_157, sec_158, sec_159, sec_160, sec_161, sec_162, sec_163, sec_164, sec_165, sec_166, sec_167, sec_168, sec_169, sec_170, sec_171, sec_172, sec_173, sec_174, sec_175, sec_176, sec_177, sec_178, sec_179, sec_180, sec_181, sec_182, sec_183, sec_184, sec_185, sec_186, sec_187, sec_188, sec_189, sec_190, sec_191, sec_192]

def sections_chunk_3 : List Sec :=
  [sec_193, sec_194, sec_195, sec_196, sec_197, sec_198, sec_199, sec_200, sec_201, sec_202, sec_203, sec_204, sec_205, sec_206, sec_207, sec_208, sec_209, sec_210, sec_211, sec_212, sec_213, sec_214, sec_215, sec_216, sec_217, sec_218, sec_219, sec_220, sec_221, sec_222, sec_223, sec_224, sec_225, sec_226, sec_227, sec_228, sec_229, sec_230, sec_231, sec_232, sec_233, sec_234, sec_235, sec_236, sec_237, sec_238, sec_239, sec_240, sec_241, sec_242, sec_243, sec_244, sec_245, sec_246, sec_247, sec_248, sec_249, sec_250, sec_251, sec_252, sec_253, sec_254, sec_255, sec_256]

def sections_chunk_4 : List Sec :=
  [sec_257, sec_258, sec_259, sec_260, sec_261, sec_262, sec_263, sec_264, sec_265, sec_266]

def sections : List Sec := sections_chunk_0 ++ (sections_chunk_1 ++ (sections_chunk_2 ++ (sections_chunk_3 ++ sections_chunk_4)))

def statute : Statute :=
  { id := "company_law"
    titleZh := "中华人民共和国公司法"
    titleEn := "Company Law of the People's Republic of China"
    level := NormLevel.nationalLaw
    enactedDate := "1993-12-29"
    effectiveDate := "2024-07-01"
    chinaLawPath := "法律/公司法"
    expectedStartArticle := 1
    sections := sections }

end CnLaw.Generated.CompanyLaw
