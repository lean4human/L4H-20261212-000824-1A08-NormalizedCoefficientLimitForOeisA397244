import Validate
namespace Hanna
theorem test2 : checkRow table 2 = true := by decide +kernel
theorem test3 : checkRow table 3 = true := by decide +kernel
theorem test4 : checkRow table 4 = true := by decide +kernel
theorem test5 : checkRow table 5 = true := by decide +kernel
theorem test6 : checkRow table 6 = true := by decide +kernel
theorem test7 : checkRow table 7 = true := by decide +kernel
theorem test8 : checkRow table 8 = true := by decide +kernel
theorem test9 : checkRow table 9 = true := by decide +kernel
theorem test11 : checkRow table 11 = true := by decide +kernel
theorem test12 : checkRow table 12 = true := by decide +kernel
theorem test13 : checkRow table 13 = true := by decide +kernel
theorem test14 : checkRow table 14 = true := by decide +kernel
theorem test15 : checkRow table 15 = true := by decide +kernel
theorem test16 : checkRow table 16 = true := by decide +kernel
theorem test17 : checkRow table 17 = true := by decide +kernel
theorem test18 : checkRow table 18 = true := by decide +kernel
theorem test19 : checkRow table 19 = true := by decide +kernel
theorem test20 : checkRow table 20 = true := by decide +kernel
theorem test21 : checkRow table 21 = true := by decide +kernel
theorem test22 : checkRow table 22 = true := by decide +kernel
theorem test23 : checkRow table 23 = true := by decide +kernel
theorem test24 : checkRow table 24 = true := by decide +kernel
theorem test25 : checkRow table 25 = true := by decide +kernel
theorem test26 : checkRow table 26 = true := by decide +kernel
theorem test27 : checkRow table 27 = true := by decide +kernel
theorem test28 : checkRow table 28 = true := by decide +kernel
theorem test29 : checkRow table 29 = true := by decide +kernel
theorem test30 : checkRow table 30 = true := by decide +kernel
theorem test31 : checkRow table 31 = true := by decide +kernel
theorem test32 : checkRow table 32 = true := by decide +kernel
theorem test33 : checkRow table 33 = true := by decide +kernel
theorem test34 : checkRow table 34 = true := by decide +kernel
theorem test35 : checkRow table 35 = true := by decide +kernel
theorem test36 : checkRow table 36 = true := by decide +kernel
theorem test37 : checkRow table 37 = true := by decide +kernel
theorem test38 : checkRow table 38 = true := by decide +kernel
theorem test39 : checkRow table 39 = true := by decide +kernel
theorem test40 : checkRow table 40 = true := by decide +kernel
theorem test41 : checkRow table 41 = true := by decide +kernel
theorem test42 : checkRow table 42 = true := by decide +kernel
theorem test43 : checkRow table 43 = true := by decide +kernel
theorem test44 : checkRow table 44 = true := by decide +kernel
theorem test45 : checkRow table 45 = true := by decide +kernel
theorem test46 : checkRow table 46 = true := by decide +kernel
theorem test47 : checkRow table 47 = true := by decide +kernel
theorem test48 : checkRow table 48 = true := by decide +kernel
theorem test49 : checkRow table 49 = true := by decide +kernel
theorem test51 : checkRow table 51 = true := by decide +kernel
theorem test52 : checkRow table 52 = true := by decide +kernel
theorem test53 : checkRow table 53 = true := by decide +kernel
theorem test54 : checkRow table 54 = true := by decide +kernel
theorem test55 : checkRow table 55 = true := by decide +kernel
theorem test56 : checkRow table 56 = true := by decide +kernel
theorem test57 : checkRow table 57 = true := by decide +kernel
theorem test58 : checkRow table 58 = true := by decide +kernel
theorem test59 : checkRow table 59 = true := by decide +kernel
theorem test60 : checkRow table 60 = true := by decide +kernel
theorem test61 : checkRow table 61 = true := by decide +kernel
theorem test62 : checkRow table 62 = true := by decide +kernel
theorem test63 : checkRow table 63 = true := by decide +kernel
theorem test64 : checkRow table 64 = true := by decide +kernel
theorem test65 : checkRow table 65 = true := by decide +kernel
theorem test66 : checkRow table 66 = true := by decide +kernel
theorem test67 : checkRow table 67 = true := by decide +kernel
theorem test68 : checkRow table 68 = true := by decide +kernel
theorem test69 : checkRow table 69 = true := by decide +kernel
theorem test70 : checkRow table 70 = true := by decide +kernel
theorem test71 : checkRow table 71 = true := by decide +kernel
theorem test72 : checkRow table 72 = true := by decide +kernel
theorem test73 : checkRow table 73 = true := by decide +kernel
theorem test74 : checkRow table 74 = true := by decide +kernel
theorem test75 : checkRow table 75 = true := by decide +kernel
theorem test76 : checkRow table 76 = true := by decide +kernel
theorem test77 : checkRow table 77 = true := by decide +kernel
theorem test78 : checkRow table 78 = true := by decide +kernel
theorem test79 : checkRow table 79 = true := by decide +kernel
theorem test80 : checkRow table 80 = true := by decide +kernel
theorem test81 : checkRow table 81 = true := by decide +kernel
theorem test82 : checkRow table 82 = true := by decide +kernel
theorem test83 : checkRow table 83 = true := by decide +kernel
theorem test84 : checkRow table 84 = true := by decide +kernel
theorem test85 : checkRow table 85 = true := by decide +kernel
theorem test86 : checkRow table 86 = true := by decide +kernel
theorem test87 : checkRow table 87 = true := by decide +kernel
theorem test88 : checkRow table 88 = true := by decide +kernel
theorem test89 : checkRow table 89 = true := by decide +kernel
theorem test90 : checkRow table 90 = true := by decide +kernel
theorem test91 : checkRow table 91 = true := by decide +kernel
theorem test92 : checkRow table 92 = true := by decide +kernel
theorem test93 : checkRow table 93 = true := by decide +kernel
theorem test94 : checkRow table 94 = true := by decide +kernel
theorem test95 : checkRow table 95 = true := by decide +kernel
theorem test96 : checkRow table 96 = true := by decide +kernel
theorem test97 : checkRow table 97 = true := by decide +kernel
theorem test98 : checkRow table 98 = true := by decide +kernel
theorem test99 : checkRow table 99 = true := by decide +kernel
theorem check_all : ∀ n, 2 ≤ n → n ≤ 100 → checkRow table n = true := by
  intro n l u
  by_cases e51 : n ≤ 51
  · by_cases e26 : n ≤ 26
    · by_cases e14 : n ≤ 14
      · by_cases e8 : n ≤ 8
        · by_cases e5 : n ≤ 5
          · by_cases e3 : n ≤ 3
            · by_cases e2 : n ≤ 2
              · have he : n = 2 := by omega
                subst n; exact test2
              · have he : n = 3 := by omega
                subst n; exact test3
            · by_cases e4 : n ≤ 4
              · have he : n = 4 := by omega
                subst n; exact test4
              · have he : n = 5 := by omega
                subst n; exact test5
          · by_cases e7 : n ≤ 7
            · by_cases e6 : n ≤ 6
              · have he : n = 6 := by omega
                subst n; exact test6
              · have he : n = 7 := by omega
                subst n; exact test7
            · have he : n = 8 := by omega
              subst n; exact test8
        · by_cases e11 : n ≤ 11
          · by_cases e10 : n ≤ 10
            · by_cases e9 : n ≤ 9
              · have he : n = 9 := by omega
                subst n; exact test9
              · have he : n = 10 := by omega
                subst n; exact test10
            · have he : n = 11 := by omega
              subst n; exact test11
          · by_cases e13 : n ≤ 13
            · by_cases e12 : n ≤ 12
              · have he : n = 12 := by omega
                subst n; exact test12
              · have he : n = 13 := by omega
                subst n; exact test13
            · have he : n = 14 := by omega
              subst n; exact test14
      · by_cases e20 : n ≤ 20
        · by_cases e17 : n ≤ 17
          · by_cases e16 : n ≤ 16
            · by_cases e15 : n ≤ 15
              · have he : n = 15 := by omega
                subst n; exact test15
              · have he : n = 16 := by omega
                subst n; exact test16
            · have he : n = 17 := by omega
              subst n; exact test17
          · by_cases e19 : n ≤ 19
            · by_cases e18 : n ≤ 18
              · have he : n = 18 := by omega
                subst n; exact test18
              · have he : n = 19 := by omega
                subst n; exact test19
            · have he : n = 20 := by omega
              subst n; exact test20
        · by_cases e23 : n ≤ 23
          · by_cases e22 : n ≤ 22
            · by_cases e21 : n ≤ 21
              · have he : n = 21 := by omega
                subst n; exact test21
              · have he : n = 22 := by omega
                subst n; exact test22
            · have he : n = 23 := by omega
              subst n; exact test23
          · by_cases e25 : n ≤ 25
            · by_cases e24 : n ≤ 24
              · have he : n = 24 := by omega
                subst n; exact test24
              · have he : n = 25 := by omega
                subst n; exact test25
            · have he : n = 26 := by omega
              subst n; exact test26
    · by_cases e39 : n ≤ 39
      · by_cases e33 : n ≤ 33
        · by_cases e30 : n ≤ 30
          · by_cases e28 : n ≤ 28
            · by_cases e27 : n ≤ 27
              · have he : n = 27 := by omega
                subst n; exact test27
              · have he : n = 28 := by omega
                subst n; exact test28
            · by_cases e29 : n ≤ 29
              · have he : n = 29 := by omega
                subst n; exact test29
              · have he : n = 30 := by omega
                subst n; exact test30
          · by_cases e32 : n ≤ 32
            · by_cases e31 : n ≤ 31
              · have he : n = 31 := by omega
                subst n; exact test31
              · have he : n = 32 := by omega
                subst n; exact test32
            · have he : n = 33 := by omega
              subst n; exact test33
        · by_cases e36 : n ≤ 36
          · by_cases e35 : n ≤ 35
            · by_cases e34 : n ≤ 34
              · have he : n = 34 := by omega
                subst n; exact test34
              · have he : n = 35 := by omega
                subst n; exact test35
            · have he : n = 36 := by omega
              subst n; exact test36
          · by_cases e38 : n ≤ 38
            · by_cases e37 : n ≤ 37
              · have he : n = 37 := by omega
                subst n; exact test37
              · have he : n = 38 := by omega
                subst n; exact test38
            · have he : n = 39 := by omega
              subst n; exact test39
      · by_cases e45 : n ≤ 45
        · by_cases e42 : n ≤ 42
          · by_cases e41 : n ≤ 41
            · by_cases e40 : n ≤ 40
              · have he : n = 40 := by omega
                subst n; exact test40
              · have he : n = 41 := by omega
                subst n; exact test41
            · have he : n = 42 := by omega
              subst n; exact test42
          · by_cases e44 : n ≤ 44
            · by_cases e43 : n ≤ 43
              · have he : n = 43 := by omega
                subst n; exact test43
              · have he : n = 44 := by omega
                subst n; exact test44
            · have he : n = 45 := by omega
              subst n; exact test45
        · by_cases e48 : n ≤ 48
          · by_cases e47 : n ≤ 47
            · by_cases e46 : n ≤ 46
              · have he : n = 46 := by omega
                subst n; exact test46
              · have he : n = 47 := by omega
                subst n; exact test47
            · have he : n = 48 := by omega
              subst n; exact test48
          · by_cases e50 : n ≤ 50
            · by_cases e49 : n ≤ 49
              · have he : n = 49 := by omega
                subst n; exact test49
              · have he : n = 50 := by omega
                subst n; exact test50
            · have he : n = 51 := by omega
              subst n; exact test51
  · by_cases e76 : n ≤ 76
    · by_cases e64 : n ≤ 64
      · by_cases e58 : n ≤ 58
        · by_cases e55 : n ≤ 55
          · by_cases e53 : n ≤ 53
            · by_cases e52 : n ≤ 52
              · have he : n = 52 := by omega
                subst n; exact test52
              · have he : n = 53 := by omega
                subst n; exact test53
            · by_cases e54 : n ≤ 54
              · have he : n = 54 := by omega
                subst n; exact test54
              · have he : n = 55 := by omega
                subst n; exact test55
          · by_cases e57 : n ≤ 57
            · by_cases e56 : n ≤ 56
              · have he : n = 56 := by omega
                subst n; exact test56
              · have he : n = 57 := by omega
                subst n; exact test57
            · have he : n = 58 := by omega
              subst n; exact test58
        · by_cases e61 : n ≤ 61
          · by_cases e60 : n ≤ 60
            · by_cases e59 : n ≤ 59
              · have he : n = 59 := by omega
                subst n; exact test59
              · have he : n = 60 := by omega
                subst n; exact test60
            · have he : n = 61 := by omega
              subst n; exact test61
          · by_cases e63 : n ≤ 63
            · by_cases e62 : n ≤ 62
              · have he : n = 62 := by omega
                subst n; exact test62
              · have he : n = 63 := by omega
                subst n; exact test63
            · have he : n = 64 := by omega
              subst n; exact test64
      · by_cases e70 : n ≤ 70
        · by_cases e67 : n ≤ 67
          · by_cases e66 : n ≤ 66
            · by_cases e65 : n ≤ 65
              · have he : n = 65 := by omega
                subst n; exact test65
              · have he : n = 66 := by omega
                subst n; exact test66
            · have he : n = 67 := by omega
              subst n; exact test67
          · by_cases e69 : n ≤ 69
            · by_cases e68 : n ≤ 68
              · have he : n = 68 := by omega
                subst n; exact test68
              · have he : n = 69 := by omega
                subst n; exact test69
            · have he : n = 70 := by omega
              subst n; exact test70
        · by_cases e73 : n ≤ 73
          · by_cases e72 : n ≤ 72
            · by_cases e71 : n ≤ 71
              · have he : n = 71 := by omega
                subst n; exact test71
              · have he : n = 72 := by omega
                subst n; exact test72
            · have he : n = 73 := by omega
              subst n; exact test73
          · by_cases e75 : n ≤ 75
            · by_cases e74 : n ≤ 74
              · have he : n = 74 := by omega
                subst n; exact test74
              · have he : n = 75 := by omega
                subst n; exact test75
            · have he : n = 76 := by omega
              subst n; exact test76
    · by_cases e88 : n ≤ 88
      · by_cases e82 : n ≤ 82
        · by_cases e79 : n ≤ 79
          · by_cases e78 : n ≤ 78
            · by_cases e77 : n ≤ 77
              · have he : n = 77 := by omega
                subst n; exact test77
              · have he : n = 78 := by omega
                subst n; exact test78
            · have he : n = 79 := by omega
              subst n; exact test79
          · by_cases e81 : n ≤ 81
            · by_cases e80 : n ≤ 80
              · have he : n = 80 := by omega
                subst n; exact test80
              · have he : n = 81 := by omega
                subst n; exact test81
            · have he : n = 82 := by omega
              subst n; exact test82
        · by_cases e85 : n ≤ 85
          · by_cases e84 : n ≤ 84
            · by_cases e83 : n ≤ 83
              · have he : n = 83 := by omega
                subst n; exact test83
              · have he : n = 84 := by omega
                subst n; exact test84
            · have he : n = 85 := by omega
              subst n; exact test85
          · by_cases e87 : n ≤ 87
            · by_cases e86 : n ≤ 86
              · have he : n = 86 := by omega
                subst n; exact test86
              · have he : n = 87 := by omega
                subst n; exact test87
            · have he : n = 88 := by omega
              subst n; exact test88
      · by_cases e94 : n ≤ 94
        · by_cases e91 : n ≤ 91
          · by_cases e90 : n ≤ 90
            · by_cases e89 : n ≤ 89
              · have he : n = 89 := by omega
                subst n; exact test89
              · have he : n = 90 := by omega
                subst n; exact test90
            · have he : n = 91 := by omega
              subst n; exact test91
          · by_cases e93 : n ≤ 93
            · by_cases e92 : n ≤ 92
              · have he : n = 92 := by omega
                subst n; exact test92
              · have he : n = 93 := by omega
                subst n; exact test93
            · have he : n = 94 := by omega
              subst n; exact test94
        · by_cases e97 : n ≤ 97
          · by_cases e96 : n ≤ 96
            · by_cases e95 : n ≤ 95
              · have he : n = 95 := by omega
                subst n; exact test95
              · have he : n = 96 := by omega
                subst n; exact test96
            · have he : n = 97 := by omega
              subst n; exact test97
          · by_cases e99 : n ≤ 99
            · by_cases e98 : n ≤ 98
              · have he : n = 98 := by omega
                subst n; exact test98
              · have he : n = 99 := by omega
                subst n; exact test99
            · have he : n = 100 := by omega
              subst n; exact test100
end Hanna
